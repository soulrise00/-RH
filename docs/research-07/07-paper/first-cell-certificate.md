# Research 07: first-cell interval certificate

Yun Jong Seok · Arithmetic Cancellation in Sparse Prime Sums

Run the [standalone reproduction script](verify_exact.py) with Python 3: `python3 verify_exact.py`. It uses only the standard library. The fixed-point mesh is 2⁻¹¹²; logarithms are enclosed by a 40-term atanh series with an explicit rational remainder. Square roots use integer bounds. The cutoff is located by a pair of certified strict/non-strict comparisons, not by rounding a floating-point approximation.

| Sample x | Cutoff D(x) | Certified interval for C(x)/x |
| ---: | ---: | :--- |
| 462 | 226 | [−0.389270366475, −0.389270366474] |
| 2048 | 877 | [−0.389367919900, −0.389367919899] |
| 3634 | 1480 | [−0.389360597864, −0.389360597863] |

The first-cell cumulative normalized cross-term is in [−0.389356253565, −0.389356253564]. The reference run passed 41,751 assertions, including checks of factorization, the cutoff, and the individual and cumulative signs. The count is not the number of sampling nodes.

This is a finite certificate. It does not establish a global cross-term bound or a theorem about the location of all zeta zeros.
