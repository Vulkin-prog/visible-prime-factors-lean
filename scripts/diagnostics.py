"""Replay the author's script, enumerate rational pools, and test new estimates."""
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import prod, sin, cos, pi
from pathlib import Path
from random import Random
import json, subprocess, sys, tempfile, zipfile

def require(flag, detail):
    if not flag:
        raise ArithmeticError(detail)

def replay(source):
    checksum = sha256(Path(source).read_bytes()).hexdigest()
    require(checksum == 'e86c91db02636a17a84d5be0d02a214852c3a85078449e081b40255c2baeed3b', checksum)
    with zipfile.ZipFile(source) as z, tempfile.TemporaryDirectory() as tmp:
        base = 'visible-prime-factors/'
        src = Path(tmp)/'checks.py'
        src.write_bytes(z.read(base+'checks.py'))
        expected = z.read(base+'verified_output.txt')
        actual = subprocess.run([sys.executable,'-I',str(src)],cwd=tmp,check=True,
                                stdout=subprocess.PIPE,timeout=120).stdout
        require(actual == expected, actual)
        return dict(archive_sha256=checksum, byte_match=True, output=actual.decode().splitlines())

def erased():
    # Test the product identity with independent rational marking weights,
    # including deterministic bits. Each tuple lists (probability, weight).
    trials = states = 0
    for n in range(1,6):
        for words in product([(F(0),1),(F(1),1),(F(2,7),3),(F(4,5),5)],repeat=n):
            q, w = zip(*words)
            predicted = sum(q[i]*w[i] for i in range(n))/sum(w)
            dist = F(0)
            for bits in product([0,1],repeat=n):
                a = [v if b else 1-v for b,v in zip(bits,q)]
                for i in range(n):
                    pruned = 0 if bits[i] else prod(a[:i]+a[i+1:])
                    dist += F(w[i],sum(w))*abs(prod(a)-pruned)/2
                    states += 1
            require(dist == predicted,(words,dist,predicted))
            trials += 1
    return dict(pools=trials, joint_states=states, arithmetic='exact rational')

def prices(n=1000000):
    # ln rounds to nearest in Decimal. At precision 40 the absolute
    # rounding error below log(10^6) is smaller than 10^(-37).
    primes = bytearray([1])*(n+1)
    for p in range(2,int(n**.5)+1):
        if primes[p]:
            primes[p*p::p] = bytes(1+(n-p*p)//p)
    with localcontext() as ctx:
        ctx.prec = 40
        dx = Decimal('1e-36')
        lo = hi = Decimal(0)
        count = 0
        for p in range(3,n+1,2):
            if not primes[p]:
                continue
            ell = Decimal(p).ln()
            count += 1
            ctx.rounding = ROUND_FLOOR
            y = (ell-dx)/(p-2)
            lo += y*y
            ctx.rounding = ROUND_CEILING
            y = (ell+dx)/(p-2)
            hi += y*y
        x = Decimal(n)
        u = x.ln()+dx
        r = x/(x-2)
        # For k>n compare log^2(k)/k^2 with its integral on (n,infinity).
        tail = r*r*(u*u+2*u+2)/x
        return dict(cutoff=n, odd_primes=count, partial_lower=str(lo), partial_upper=str(hi),
                    all_integer_tail_upper=str(tail), full_upper=str(hi+tail))

def frequencies():
    def sinc(x):
        return sin(x)/x if x else 1.
    def energy(a,z):
        return sum((u*v.conjugate()).real*sinc(x-y)
                   for x,u in zip(a,z) for y,v in zip(a,z))
    rng = Random(24578867)
    tests = 0
    for n in range(1,17):
        for step in (.0001, .5, 1., 1.0000001, pi, 50.):
            for _ in range(32):
                a = [rng.randint(-8,8)*step for _ in range(n)]
                w = [rng.randrange(1,50) for _ in a]
                w = [x/sum(w) for x in w]
                angles = [rng.uniform(-pi,pi) for _ in a]
                z = [x*rng.choice([1.,.8,.01])*complex(cos(t),sin(t)) for x,t in zip(w,angles)]
                b = sum(u*v for x,u in zip(a,w) for y,v in zip(a,w) if abs(x-y)<=1)
                c = energy(a,w)
                value = energy(a,z)
                tol = 1e-11
                require(3*b/8<=c+tol and value<=4*c+tol and value<=10*b+tol,(a,w,z))
                tests += 1
    return dict(direct_sinc_checks=tests, tolerance=tol, arithmetic='binary64 diagnostics')

if __name__ == '__main__':
    print(json.dumps(dict(zenodo=replay(sys.argv[1]), erasure=erased(),
        price_constant=prices(), windows=frequencies()),ensure_ascii=False,indent=2))
