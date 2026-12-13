# Constructing a finite block

The compiler chooses covers by conditional expectation. It evaluates a fixed loss for each candidate by rounding each positive summand upward to a multiple of one eighth. It builds the counting tables from lower dimensions and tries the two directions of the next step. The decision compiler tries every admissible cut size.

Run the exact tests from this directory with Python 3.10 or later.

```sh
python -B check.py
```

The output is recorded in `check.txt`. The tests compare every matrix entry of 90 complete blocks and 504 individual bucket steps with bitwise disjointness. Two additional cases at ten and eleven bits exercise the branch in which the initial probability is strictly below one. No random experiment or floating-point computation enters these tests.

For a small example, run the following code from this directory.

```python
from fractions import Fraction
from construct import block_size, compile_net, price8

theta = Fraction(1, 3)
tables = compile_net(7, theta, 4, decision=False, m=1)
block = tables[2]                       # tilt 2/4
print(len(block))                       # number of colors
print(Fraction(price8(block, theta, Fraction(1, 2)), 8))
print(block_size(Fraction(1, 100)))      # sufficient K, do not materialize
```

A table is a tuple of colors. Each color is a tuple of pairs of integer-mask lists. A pair describes one rectangle by its rows and columns. Counting gives a partition, and decision permits overlaps. The explicit drop parameter in the example forces a recursive step on a small block. For the rate bound, use a square length K and the default drop size equal to its square root.

The function `block_size` takes a positive rational allowance in bits per coordinate, at most one. It returns a sufficient length for the local bound. That value may be very large. Building the tables still takes exponential time in K, even though K is independent of the input size once the desired accuracy is fixed.
