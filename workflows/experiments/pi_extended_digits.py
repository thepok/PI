"""Generate verified fractional digits of pi. Run from the repository root.

Usage: python workflows/experiments/pi_extended_digits.py OUTPUT
Requires Python 3.10+ and gmpy2. OUTPUT contains only fractional digits and LF.
"""
import argparse
from hashlib import sha256
from pathlib import Path

import gmpy2 as g


DEFAULT_LENGTH = 16_777_316
TRACKED = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"


def scaled_floor(bound, five_power, length):
    """Compute floor(bound * 10**length) exactly by integer arithmetic."""
    num, den = bound.as_integer_ratio()
    shift = den.bit_length() - 1
    if den != g.mpz(1) << shift or shift < length:
        raise ArithmeticError("unexpected dyadic denominator")
    return (num * five_power) >> (shift - length)


def fractional_digits(length):
    five_power = g.mpz(5) ** length
    bits = five_power.bit_length() + length + 128
    with g.context(precision=bits, round=g.RoundDown):
        lo = g.const_pi()
    with g.context(precision=bits, round=g.RoundUp):
        hi = g.const_pi()
    if not 3 < lo < hi < 4:
        raise ArithmeticError("invalid directed bounds")
    integer = scaled_floor(lo, five_power, length)
    if integer != scaled_floor(hi, five_power, length):
        raise ArithmeticError("directed bounds disagree, increase precision")
    text = integer.digits(10)
    if len(text) != length + 1 or text[0] != "3":
        raise ArithmeticError("unexpected decimal representation")
    return text[1:].encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--length", type=int, default=DEFAULT_LENGTH)
    parser.add_argument("--tracked", type=Path, default=TRACKED)
    args = parser.parse_args()
    if args.length < 4_700_000:
        parser.error("--length must allow checking the 4,700,000 tracked digits")
    if args.output.resolve() == args.tracked.resolve():
        parser.error("output must be separate from the tracked input")
    tracked = args.tracked.read_bytes().strip()
    if (len(tracked) != 4_700_000 or not tracked.isdigit()
            or sha256(tracked + b"\n").hexdigest() != CHECKSUM):
        raise ValueError("unexpected tracked pi digits")
    print("gmpy2", g.version(), g.mpfr_version(), flush=True)
    data = fractional_digits(args.length)
    if not data.startswith(tracked):
        raise ArithmeticError("computed digits disagree with tracked prefix")
    print("Verified both scaled floors and all tracked digits.", flush=True)
    payload = data + b"\n"
    args.output.write_bytes(payload)
    if args.output.read_bytes() != payload:
        raise OSError("written digits failed readback")
    print("fractional digits", len(data))
    print("SHA256 including LF", sha256(payload).hexdigest())


if __name__ == "__main__":
    main()
