"""Integer bounds on repeated primitive numerators in one residue class."""
from math import isqrt
from pathlib import Path


def masks(digits, k, places):
    N = 1 << k
    H = isqrt(k)
    q = 1
    while 3*q <= 2*k:
        q *= 3
    scale = 10**places
    limits = []
    for t in range(H//2+1, H+1):
        m = 10**t-1
        while m % 3 == 0:
            m //= 3
        limits.append((t,m,q*m,{},{}))
    B = scale//10**H
    if min(B, scale//2-B) <= max(z[2] for z in limits):
        raise ValueError("insufficient guard digits")
    x = int(digits[N:N+places])
    for n in range(N,2*N+k):
        for t,m,D,lower,upper in limits:
            y = D*x
            p = (y+scale//2)//scale
            if p%3 == 0:
                continue
            e = y-p*scale
            if e<B and e+D>-B:
                s,a = divmod(p,m)
                upper[a] = upper.get(a,0) | 1 << (s%q)
                if -B<e and e+D<B:
                    lower[a] = lower.get(a,0) | 1 << (s%q)
        x = (10*x+digits[n+places]-48)%scale
    out=[]
    for t,m,D,lower,upper in limits:
        if lower!=upper:
            raise ArithmeticError('increase precision')
        r,a=max(((v.bit_count(),a) for a,v in lower.items()),default=(0,0))
        out.append((r,t,m,a))
    return max(out)


if __name__ == '__main__':
    data=(Path(__file__).parent / 'data' / 'pi_digits_4700000.txt').read_bytes().strip()
    if not (data.startswith(b"14159265") and data.isdigit() and len(data)>=(1<<22)+50):
        raise ValueError('need first 4194354 fractional pi digits')
    control=b''.join((b'12' if i.bit_count()%2 else b'11')
                     for i in range(len(data)//2))
    print("k pi_count t m residue control_count")
    for k in range(9,22):
        print(k,*masks(data,k,19),masks(control,k,19)[0],flush=True)
