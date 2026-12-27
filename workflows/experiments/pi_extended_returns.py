"""Repeat three earlier PI tests at k=22,23 with the extended digits."""
from hashlib import sha256
from pathlib import Path
import sys

from pi_primitive_return import scan
from pi_period_depth import depth
from pi_repeated_residues import masks


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes().strip()
    if sha256(data+b"\n").hexdigest() != (
            "88883b93aa8f21487bdb3877c4359a5f848fb8ed31385808e4bf41b3f4ca3510"):
        raise ValueError("unexpected extended digits")
    control = bytearray(b"11"*(len(data)//2))
    control[1::2] = bytes(49+(i.bit_count() & 1) for i in range(len(data)//2))
    print("input k q hits q0 hits0 depth R t m b")
    for name,raw in (("pi",data),("control",control)):
        for k in (22,23):
            q,hits,_ = scan(raw,k,False)
            q0,hits0,_ = scan(raw,k,True)
            h = depth(raw,k,19)
            r = masks(raw,k,19)
            print(name,k,q,hits,q0,hits0,h,*r,flush=True)
