"""Recover and check the certified interval using GNU coreutils factor."""

from math import prod
from shutil import which
from subprocess import check_output


def factor_all(numbers):
    program = which("gfactor") or which("factor")
    if not program:
        raise SystemExit("Install GNU coreutils to use the independent arithmetic check.")
    if "GNU coreutils" not in check_output([program, "--version"], text=True):
        raise SystemExit("This script expects GNU coreutils factor.")
    lines = check_output([program, *map(str, numbers)], text=True).splitlines()
    result = {}
    for line in lines:
        value, factors = line.split(":")
        value = int(value)
        factors = list(map(int, factors.split()))
        if prod(factors) != value:
            raise ValueError(f"Factorization does not multiply out for {value}")
        result[value] = factors
    return result


def main():
    p = 7182970057
    square = p * p
    left_barrier = 51595058839758583159
    right_barrier = 51595058839758583469
    factors = factor_all([p, left_barrier, right_barrier, *range(square - 23, square + 24)])
    for prime in (p, left_barrier, right_barrier):
        assert factors[prime] == [prime]
    assert factors[square] == [p, p]

    start = end = square
    while max(factors[start - 1]) <= p:
        start -= 1
    while max(factors[end + 1]) <= p:
        end += 1
    assert (start, end) == (51595058839758583230, 51595058839758583252)
    for neighbor in (start - 1, end + 1):
        q = max(factors[neighbor])
        assert left_barrier < neighbor < right_barrier
        assert right_barrier - left_barrier < q and q * q > right_barrier
    print(f"[{start}, {end}], width {end-start}, {end-start+1} integers, p² at offset {square-start}")
    print("Both excluded neighbors pass the prime-barrier criterion.")


if __name__ == "__main__":
    main()
