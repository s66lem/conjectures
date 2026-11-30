r"""Verifier for the Ivanco supermagic torus results (C_n x C_m with min(n, m) <= 5, and C_7 x C_{4k}).

Run: python -O -W error verify.py   (standard library only; a failed check raises SystemExit)

For each base structure (n, m0) it checks
  * the base labeling is supermagic (labels 1..2nm, all vertex weights 4nm+2);
  * the insertion structure (S1)-(S4), which by the Insertion Lemma makes C_n x C_m supermagic for
    every m = m0 + 4k;
  * the lemma itself on this data: it applies the insertion until m >= 40 and checks every
    resulting labeling directly.
It also checks the two-type labeling of C_3 x C_3, the default-type parity identity behind the
obstruction for n odd, m = 2 (mod 4), and that the bases cover every C_n x C_m with
n, m >= 3 and min(n, m) <= 5, and every C_7 x C_{4k}, without using earlier theorems.
"""
BASES = [{'n': 3, 'm': 4, 'y0': 0, 'y1': 2, 'r0': 1, 'r1': 0, 'ys': None, 'T': 9, 'L': {'h,0,0': 3, 'v,0,0': 9, 'h,0,1': 9, 'v,0,1': 1, 'h,0,2': 5, 'v,0,2': 4, 'h,0,3': 12, 'v,0,3': 12, 'h,1,0': 2, 'v,1,0': 3, 'h,1,1': 7, 'v,1,1': 8, 'h,1,2': 4, 'v,1,2': 7, 'h,1,3': 10, 'v,1,3': 2, 'h,2,0': 8, 'v,2,0': 6, 'h,2,1': 11, 'v,2,1': 11, 'h,2,2': 6, 'v,2,2': 10, 'h,2,3': 1, 'v,2,3': 5}, 'W': [[19, 21, 13], [10, 12, 11]]}, {'n': 3, 'm': 5, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 12, 'L': {'h,0,0': 7, 'v,0,0': 10, 'h,0,1': 9, 'v,0,1': 7, 'h,0,2': 6, 'v,0,2': 3, 'h,0,3': 3, 'v,0,3': 5, 'h,0,4': 14, 'v,0,4': 15, 'h,1,0': 1, 'v,1,0': 1, 'h,1,1': 12, 'v,1,1': 6, 'h,1,2': 5, 'v,1,2': 14, 'h,1,3': 13, 'v,1,3': 13, 'h,1,4': 10, 'v,1,4': 8, 'h,2,0': 4, 'v,2,0': 11, 'h,2,1': 11, 'v,2,1': 9, 'h,2,2': 15, 'v,2,2': 12, 'h,2,3': 2, 'v,2,3': 4, 'h,2,4': 8, 'v,2,4': 2}, 'W': [[14, 22, 20], [18, 17, 15]]}, {'n': 3, 'm': 6, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': 2, 'T': 12, 'L': {'h,0,0': 5, 'v,0,0': 11, 'h,0,1': 1, 'v,0,1': 1, 'h,0,2': 3, 'v,0,2': 12, 'h,0,3': 6, 'v,0,3': 13, 'h,0,4': 15, 'v,0,4': 7, 'h,0,5': 18, 'v,0,5': 18, 'h,1,0': 4, 'v,1,0': 4, 'h,1,1': 3, 'v,1,1': 6, 'h,1,2': 13, 'v,1,2': 2, 'h,1,3': 8, 'v,1,3': 8, 'h,1,4': 16, 'v,1,4': 17, 'h,1,5': 11, 'v,1,5': 9, 'h,2,0': 9, 'v,2,0': 12, 'h,2,1': 2, 'v,2,1': 5, 'h,2,2': 10, 'v,2,2': 10, 'h,2,3': 14, 'v,2,3': 16, 'h,2,4': 17, 'v,2,4': 14, 'h,2,5': 7, 'v,2,5': 15}, 'W': [[20, 22, 18], [24, 23, 19]]}, {'n': 3, 'm': 7, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 14, 'L': {'h,0,0': 7, 'v,0,0': 7, 'h,0,1': 11, 'v,0,1': 8, 'h,0,2': 6, 'v,0,2': 1, 'h,0,3': 1, 'v,0,3': 5, 'h,0,4': 20, 'v,0,4': 15, 'h,0,5': 15, 'v,0,5': 14, 'h,0,6': 13, 'v,0,6': 9, 'h,1,0': 14, 'v,1,0': 17, 'h,1,1': 5, 'v,1,1': 11, 'h,1,2': 8, 'v,1,2': 12, 'h,1,3': 17, 'v,1,3': 20, 'h,1,4': 16, 'v,1,4': 18, 'h,1,5': 2, 'v,1,5': 4, 'h,1,6': 10, 'v,1,6': 3, 'h,2,0': 12, 'v,2,0': 13, 'h,2,1': 9, 'v,2,1': 10, 'h,2,2': 19, 'v,2,2': 16, 'h,2,3': 3, 'v,2,3': 2, 'h,2,4': 21, 'v,2,4': 6, 'h,2,5': 4, 'v,2,5': 21, 'h,2,6': 18, 'v,2,6': 19}, 'W': [[22, 18, 15], [16, 25, 20]]}, {'n': 4, 'm': 4, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 16, 'L': {'h,0,0': 7, 'v,0,0': 15, 'h,0,1': 6, 'v,0,1': 8, 'h,0,2': 11, 'v,0,2': 3, 'h,0,3': 12, 'v,0,3': 11, 'h,1,0': 3, 'v,1,0': 2, 'h,1,1': 15, 'v,1,1': 10, 'h,1,2': 4, 'v,1,2': 16, 'h,1,3': 14, 'v,1,3': 7, 'h,2,0': 10, 'v,2,0': 13, 'h,2,1': 9, 'v,2,1': 9, 'h,2,2': 8, 'v,2,2': 1, 'h,2,3': 5, 'v,2,3': 6, 'h,3,0': 1, 'v,3,0': 4, 'h,3,1': 13, 'v,3,1': 5, 'h,3,2': 2, 'v,3,2': 14, 'h,3,3': 16, 'v,3,3': 12}, 'W': [[28, 27, 18, 32], [30, 20, 24, 21]], 'P': [[17, 13, 15, 18], [16, 19, 14, 20]]}, {'n': 4, 'm': 5, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 20, 'L': {'h,0,0': 20, 'v,0,0': 20, 'h,0,1': 5, 'v,0,1': 11, 'h,0,2': 15, 'v,0,2': 18, 'h,0,3': 2, 'v,0,3': 10, 'h,0,4': 6, 'v,0,4': 5, 'h,1,0': 18, 'v,1,0': 1, 'h,1,1': 9, 'v,1,1': 16, 'h,1,2': 13, 'v,1,2': 4, 'h,1,3': 10, 'v,1,3': 13, 'h,1,4': 3, 'v,1,4': 8, 'h,2,0': 17, 'v,2,0': 17, 'h,2,1': 11, 'v,2,1': 12, 'h,2,2': 12, 'v,2,2': 19, 'h,2,3': 16, 'v,2,3': 15, 'h,2,4': 1, 'v,2,4': 9, 'h,3,0': 19, 'v,3,0': 6, 'h,3,1': 7, 'v,3,1': 14, 'h,3,2': 14, 'v,3,2': 2, 'h,3,3': 8, 'v,3,3': 7, 'h,3,4': 4, 'v,3,4': 3}, 'W': [[26, 22, 24, 28], [32, 30, 29, 31]], 'P': [[22, 18, 23, 24], [20, 19, 21, 17]]}, {'n': 4, 'm': 6, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 14, 'L': {'h,0,0': 5, 'v,0,0': 1, 'h,0,1': 7, 'v,0,1': 10, 'h,0,2': 14, 'v,0,2': 16, 'h,0,3': 18, 'v,0,3': 24, 'h,0,4': 19, 'v,0,4': 20, 'h,0,5': 9, 'v,0,5': 6, 'h,1,0': 4, 'v,1,0': 15, 'h,1,1': 10, 'v,1,1': 4, 'h,1,2': 20, 'v,1,2': 14, 'h,1,3': 22, 'v,1,3': 18, 'h,1,4': 17, 'v,1,4': 19, 'h,1,5': 12, 'v,1,5': 23, 'h,2,0': 6, 'v,2,0': 12, 'h,2,1': 1, 'v,2,1': 3, 'h,2,2': 24, 'v,2,2': 11, 'h,2,3': 15, 'v,2,3': 21, 'h,2,4': 11, 'v,2,4': 7, 'h,2,5': 21, 'v,2,5': 9, 'h,3,0': 2, 'v,3,0': 13, 'h,3,1': 3, 'v,3,1': 2, 'h,3,2': 13, 'v,3,2': 5, 'h,3,3': 16, 'v,3,3': 8, 'h,3,4': 8, 'v,3,4': 17, 'h,3,5': 23, 'v,3,5': 22}, 'W': [[24, 27, 28, 30], [16, 15, 29, 25]], 'P': [[15, 16, 18, 14], [12, 13, 17, 11]]}, {'n': 4, 'm': 7, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 14, 'L': {'h,0,0': 4, 'v,0,0': 12, 'h,0,1': 14, 'v,0,1': 10, 'h,0,2': 8, 'v,0,2': 3, 'h,0,3': 17, 'v,0,3': 1, 'h,0,4': 12, 'v,0,4': 7, 'h,0,5': 19, 'v,0,5': 6, 'h,0,6': 25, 'v,0,6': 28, 'h,1,0': 2, 'v,1,0': 13, 'h,1,1': 13, 'v,1,1': 5, 'h,1,2': 1, 'v,1,2': 11, 'h,1,3': 27, 'v,1,3': 27, 'h,1,4': 3, 'v,1,4': 23, 'h,1,5': 7, 'v,1,5': 4, 'h,1,6': 23, 'v,1,6': 2, 'h,2,0': 9, 'v,2,0': 14, 'h,2,1': 5, 'v,2,1': 9, 'h,2,2': 21, 'v,2,2': 15, 'h,2,3': 26, 'v,2,3': 20, 'h,2,4': 15, 'v,2,4': 18, 'h,2,5': 10, 'v,2,5': 21, 'h,2,6': 18, 'v,2,6': 26, 'h,3,0': 11, 'v,3,0': 17, 'h,3,1': 6, 'v,3,1': 8, 'h,3,2': 28, 'v,3,2': 19, 'h,3,3': 16, 'v,3,3': 24, 'h,3,4': 24, 'v,3,4': 22, 'h,3,5': 22, 'v,3,5': 25, 'h,3,6': 20, 'v,3,6': 16}, 'W': [[24, 23, 15, 16], [17, 19, 28, 26]], 'P': [[12, 13, 11, 16], [14, 18, 15, 17]]}, {'n': 5, 'm': 4, 'y0': 0, 'y1': 2, 'r0': 1, 'r1': 0, 'ys': None, 'T': 11, 'L': {'h,0,0': 1, 'v,0,0': 16, 'h,0,1': 14, 'v,0,1': 7, 'h,0,2': 5, 'v,0,2': 10, 'h,0,3': 19, 'v,0,3': 19, 'h,1,0': 2, 'v,1,0': 1, 'h,1,1': 17, 'v,1,1': 12, 'h,1,2': 6, 'v,1,2': 13, 'h,1,3': 15, 'v,1,3': 2, 'h,2,0': 9, 'v,2,0': 20, 'h,2,1': 20, 'v,2,1': 17, 'h,2,2': 8, 'v,2,2': 15, 'h,2,3': 12, 'v,2,3': 18, 'h,3,0': 10, 'v,3,0': 3, 'h,3,1': 18, 'v,3,1': 11, 'h,3,2': 11, 'v,3,2': 14, 'h,3,3': 13, 'v,3,3': 6, 'h,4,0': 3, 'v,4,0': 4, 'h,4,1': 16, 'v,4,1': 8, 'h,4,2': 7, 'v,4,2': 9, 'h,4,3': 4, 'v,4,3': 5}, 'W': [[15, 13, 12, 14, 17], [20, 16, 18, 19, 24]]}, {'n': 5, 'm': 5, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 14, 'L': {'h,0,0': 9, 'v,0,0': 11, 'h,0,1': 3, 'v,0,1': 9, 'h,0,2': 14, 'v,0,2': 16, 'h,0,3': 17, 'v,0,3': 24, 'h,0,4': 6, 'v,0,4': 21, 'h,1,0': 1, 'v,1,0': 14, 'h,1,1': 13, 'v,1,1': 5, 'h,1,2': 23, 'v,1,2': 20, 'h,1,3': 19, 'v,1,3': 18, 'h,1,4': 24, 'v,1,4': 22, 'h,2,0': 5, 'v,2,0': 12, 'h,2,1': 8, 'v,2,1': 8, 'h,2,2': 25, 'v,2,2': 13, 'h,2,3': 16, 'v,2,3': 23, 'h,2,4': 21, 'v,2,4': 15, 'h,3,0': 4, 'v,3,0': 10, 'h,3,1': 10, 'v,3,1': 6, 'h,3,2': 20, 'v,3,2': 17, 'h,3,3': 22, 'v,3,3': 19, 'h,3,4': 18, 'v,3,4': 25, 'h,4,0': 2, 'v,4,0': 4, 'h,4,1': 7, 'v,4,1': 3, 'h,4,2': 11, 'v,4,2': 1, 'h,4,3': 15, 'v,4,3': 7, 'h,4,4': 12, 'v,4,4': 2}, 'W': [[18, 34, 32, 31, 26], [20, 15, 19, 16, 17]]}, {'n': 5, 'm': 6, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': 2, 'T': 16, 'L': {'h,0,0': 12, 'v,0,0': 20, 'h,0,1': 1, 'v,0,1': 2, 'h,0,2': 13, 'v,0,2': 29, 'h,0,3': 18, 'v,0,3': 17, 'h,0,4': 9, 'v,0,4': 23, 'h,0,5': 27, 'v,0,5': 29, 'h,1,0': 2, 'v,1,0': 12, 'h,1,1': 10, 'v,1,1': 10, 'h,1,2': 18, 'v,1,2': 21, 'h,1,3': 25, 'v,1,3': 24, 'h,1,4': 24, 'v,1,4': 26, 'h,1,5': 30, 'v,1,5': 25, 'h,2,0': 3, 'v,2,0': 5, 'h,2,1': 16, 'v,2,1': 9, 'h,2,2': 8, 'v,2,2': 3, 'h,2,3': 22, 'v,2,3': 6, 'h,2,4': 19, 'v,2,4': 15, 'h,2,5': 14, 'v,2,5': 8, 'h,3,0': 4, 'v,3,0': 14, 'h,3,1': 6, 'v,3,1': 1, 'h,3,2': 13, 'v,3,2': 16, 'h,3,3': 20, 'v,3,3': 27, 'h,3,4': 23, 'v,3,4': 28, 'h,3,5': 15, 'v,3,5': 30, 'h,4,0': 7, 'v,4,0': 19, 'h,4,1': 5, 'v,4,1': 11, 'h,4,2': 28, 'v,4,2': 17, 'h,4,3': 21, 'v,4,3': 22, 'h,4,4': 11, 'v,4,4': 4, 'h,4,5': 26, 'v,4,5': 7}, 'W': [[17, 29, 34, 28, 20], [31, 19, 18, 33, 35]]}, {'n': 5, 'm': 7, 'y0': 0, 'y1': 1, 'r0': 0, 'r1': 1, 'ys': None, 'T': 18, 'L': {'h,0,0': 10, 'v,0,0': 24, 'h,0,1': 9, 'v,0,1': 6, 'h,0,2': 17, 'v,0,2': 25, 'h,0,3': 25, 'v,0,3': 34, 'h,0,4': 20, 'v,0,4': 17, 'h,0,5': 23, 'v,0,5': 23, 'h,0,6': 29, 'v,0,6': 21, 'h,1,0': 12, 'v,1,0': 16, 'h,1,1': 5, 'v,1,1': 11, 'h,1,2': 34, 'v,1,2': 14, 'h,1,3': 2, 'v,1,3': 2, 'h,1,4': 27, 'v,1,4': 12, 'h,1,5': 22, 'v,1,5': 26, 'h,1,6': 28, 'v,1,6': 29, 'h,2,0': 7, 'v,2,0': 22, 'h,2,1': 14, 'v,2,1': 10, 'h,2,2': 19, 'v,2,2': 19, 'h,2,3': 18, 'v,2,3': 35, 'h,2,4': 1, 'v,2,4': 7, 'h,2,5': 30, 'v,2,5': 5, 'h,2,6': 31, 'v,2,6': 32, 'h,3,0': 15, 'v,3,0': 4, 'h,3,1': 4, 'v,3,1': 9, 'h,3,2': 33, 'v,3,2': 18, 'h,3,3': 32, 'v,3,3': 30, 'h,3,4': 8, 'v,3,4': 33, 'h,3,5': 24, 'v,3,5': 27, 'h,3,6': 11, 'v,3,6': 3, 'h,4,0': 6, 'v,4,0': 15, 'h,4,1': 16, 'v,4,1': 13, 'h,4,2': 3, 'v,4,2': 1, 'h,4,3': 35, 'v,4,3': 8, 'h,4,4': 26, 'v,4,4': 28, 'h,4,5': 21, 'v,4,5': 20, 'h,4,6': 13, 'v,4,6': 31}, 'W': [[28, 19, 22, 20, 37], [33, 38, 23, 31, 21]]}, {'n': 7, 'm': 4, 'y0': 0, 'y1': 2, 'r0': 1, 'r1': 0, 'ys': None, 'T': 27, 'L': {'h,0,0': 5, 'v,0,0': 16, 'h,0,1': 17, 'v,0,1': 1, 'h,0,2': 15, 'v,0,2': 4, 'h,0,3': 13, 'v,0,3': 19, 'h,1,0': 23, 'v,1,0': 14, 'h,1,1': 2, 'v,1,1': 24, 'h,1,2': 25, 'v,1,2': 23, 'h,1,3': 7, 'v,1,3': 13, 'h,2,0': 21, 'v,2,0': 15, 'h,2,1': 28, 'v,2,1': 25, 'h,2,2': 22, 'v,2,2': 27, 'h,2,3': 8, 'v,2,3': 17, 'h,3,0': 12, 'v,3,0': 7, 'h,3,1': 19, 'v,3,1': 6, 'h,3,2': 18, 'v,3,2': 10, 'h,3,3': 10, 'v,3,3': 11, 'h,4,0': 1, 'v,4,0': 8, 'h,4,1': 27, 'v,4,1': 22, 'h,4,2': 9, 'v,4,2': 26, 'h,4,3': 14, 'v,4,3': 12, 'h,5,0': 24, 'v,5,0': 20, 'h,5,1': 3, 'v,5,1': 5, 'h,5,2': 26, 'v,5,2': 3, 'h,5,3': 4, 'v,5,3': 18, 'h,6,0': 6, 'v,6,0': 2, 'h,6,1': 20, 'v,6,1': 21, 'h,6,2': 11, 'v,6,2': 28, 'h,6,3': 16, 'v,6,3': 9}, 'W': [[55, 42, 32, 31, 48, 28, 44], [38, 30, 35, 41, 47, 36, 45]]}]
S0_3X3 = {'h,0,0': 5, 'v,0,0': 4, 'h,0,1': 2, 'v,0,1': 2, 'h,0,2': 8, 'v,0,2': 7, 'h,1,0': 1, 'v,1,0': 1, 'h,1,1': 9, 'v,1,1': 8, 'h,1,2': 4, 'v,1,2': 6, 'h,2,0': 7, 'v,2,0': 9, 'h,2,1': 6, 'v,2,1': 5, 'h,2,2': 3, 'v,2,2': 3}
MMAX = 400

MMAX = 400


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def solve_alt(g):
    n = len(g)
    out = []
    for x in range(n):
        s = sum((-1) ** j * g[(x - j) % n] for j in range(n))
        require(s % 2 == 0, 'non-integral inserted label')
        out.append(s // 2)
    return out


def load(b):
    n, m, ys = b['n'], b['m'], b.get('ys')
    bot = {}
    for x in range(n):
        for y in range(m):
            bot['h', x, y] = True
            bot['v', x, y] = False
    if ys is not None:
        for e in (('h', 0, ys), ('h', 1, ys)):
            bot[e] = False
        for e in (('v', 0, ys), ('v', 0, (ys + 1) % m)):
            bot[e] = True
    L = {}
    for k, v in b['L'].items():
        t, x, y = k.split(',')
        L[t, int(x), int(y)] = v
    H = [[(L['h', x, y], bot['h', x, y]) for x in range(n)] for y in range(m)]  # edge column y
    V = [[(L['v', x, y], bot['v', x, y]) for x in range(n)] for y in range(m)]  # vertex column y
    s = dict(n=n, m=m, T=b['T'], W=[list(w) for w in b['W']], H=H, V=V,
             sites=[(b['y0'], b['r0']), (b['y1'], b['r1'])])
    if b.get('P'):
        s['P'] = [list(p) for p in b['P']]
    else:
        require(n % 2 == 1, 'P must be stored when n is even')
        s['P'] = [solve_alt([H[y][x][0] + s['W'][k][x] for x in range(n)])
                  for k, (y, _) in enumerate(s['sites'])]
    return s


def incidences(s):
    """vertex -> list of (L, bottom?) of its four edges."""
    n, m = s['n'], s['m']
    inc = {}
    for y in range(m):
        for x in range(n):
            inc.setdefault((x, y), []).append(s['H'][y][x])
            inc.setdefault((x, (y + 1) % m), []).append(s['H'][y][x])
            inc.setdefault((x, y), []).append(s['V'][y][x])
            inc.setdefault(((x + 1) % n, y), []).append(s['V'][y][x])
    return inc


def supermagic(s):
    n, m = s['n'], s['m']
    N = n * m
    labels = []
    w = {}
    for v, es in incidences(s).items():
        w[v] = sum(l if b else 2 * N + 1 - l for l, b in es)
    for y in range(m):
        for x in range(n):
            for l, b in (s['H'][y][x], s['V'][y][x]):
                labels.append(l if b else 2 * N + 1 - l)
    return sorted(labels) == list(range(1, 2 * N + 1)) and set(w.values()) == {4 * N + 2}


def structure(s):
    """Checks S0-S4 (NOTES.md)."""
    n, m, T = s['n'], s['m'], s['T']
    N, F = n * m, 4 * n
    bot = [l for y in range(m) for x in range(n) for l, b in (s['H'][y][x], s['V'][y][x]) if b]
    top = [l for y in range(m) for x in range(n) for l, b in (s['H'][y][x], s['V'][y][x]) if not b]
    require(sorted(bot) == list(range(1, N + 1)) and sorted(top) == list(range(1, N + 1)), 'S0 bijection')
    inc = incidences(s)
    for v, es in inc.items():
        require(sum(b for _, b in es) == 2, 'S0 two bottom edges per vertex')
        require(sum(l for l, b in es if b) == sum(l for l, b in es if not b), 'S0 vertex balance')
    (y0, r0), (y1, r1) = s['sites']
    require(y0 != y1, 'distinct sites')
    A = [[s['H'][y][x] for x in range(n)] for y, _ in s['sites']]
    require(all(b for col in A for _, b in col), 'S1 site edges bottom')
    require(all(T - F < l <= T for col in A for l, _ in col), 'S1 window')
    new = [l + F for col in A for l, _ in col] + [w for W in s['W'] for w in W]
    require(sorted(new) == list(range(T + 1, T + F + 1)), 'S2 fill')
    for k in range(2):
        P, W = s['P'][k], s['W'][k]
        require(all(P[x] + P[x - 1] == A[k][x][0] + W[x] for x in range(n)), 'S3 vertex equation')
    Pall = s['P'][0] + s['P'][1]
    require(sorted(Pall + [p + 2 * n for p in Pall]) == list(range(T - n + 1, T + 3 * n + 1)), 'S3 fill')
    hi = lambda l, b: l > T if b else l > T - n
    for (x, y), es in inc.items():
        site = sum(1 for yy, r in s['sites'] if (r == 1 and y == (yy + 1) % m) or (r == 0 and y == yy))
        require(sum(hi(l, b) for l, b in es if b) + site == sum(hi(l, b) for l, b in es if not b), 'S4 balance')
    return True


def grow(s):
    n, m, T = s['n'], s['m'], s['T']
    F = 4 * n
    sh = lambda e: (e[0] + F if e[0] > (T if e[1] else T - n) else e[0], e[1])
    site = {y: (k, r) for k, (y, r) in enumerate(s['sites'])}
    H2, V2, ns = [], [], {}
    for y in range(m):
        V2.append([sh(e) for e in s['V'][y]])
        if y not in site:
            H2.append([sh(e) for e in s['H'][y]])
            continue
        k, r = site[y]
        a = [e[0] for e in s['H'][y]]
        w, p = s['W'][k], s['P'][k]
        bo = lambda vs: [(v, True) for v in vs]
        tp = lambda vs: [(v, False) for v in vs]
        if r == 1:   # y -A- P -W- Q -(A+4n)- y+1 ; verticals P at P, P+2n at Q
            H2 += [bo(a), bo(w), bo([v + F for v in a])]
            V2 += [tp(p), tp([v + 2 * n for v in p])]
            ns[k] = len(H2) - 1
        else:        # y -(A+4n)- P -W- Q -A- y+1 ; verticals P+2n at P, P at Q
            H2 += [bo([v + F for v in a]), bo(w), bo(a)]
            V2 += [tp([v + 2 * n for v in p]), tp(p)]
            ns[k] = len(H2) - 3
    return dict(n=n, m=m + 4, T=T + F, H=H2, V=V2,
                W=[[v + F for v in W] for W in s['W']], P=[[v + F for v in P] for P in s['P']],
                sites=[(ns[0], s['sites'][0][1]), (ns[1], s['sites'][1][1])])


def direct_ok(n, m, lab):
    """lab: {'h': [[..]] (n x m), 'v': [[..]]} actual labels; horizontal (x,y)-(x,y+1), vertical (x,y)-(x+1,y)."""
    N = n * m
    h, v = lab['h'], lab['v']
    flat = [h[x][y] for x in range(n) for y in range(m)] + [v[x][y] for x in range(n) for y in range(m)]
    if sorted(flat) != list(range(1, 2 * N + 1)):
        return False
    return all(h[x][y] + h[x][y - 1] + v[x][y] + v[x - 1][y] == 4 * N + 2 for x in range(n) for y in range(m))



def s0_ok(n, m, L):
    """Two-type check with default types (horizontal bottom, vertical top)."""
    N = n * m
    h = sorted(L[f'h,{x},{y}'] for x in range(n) for y in range(m))
    v = sorted(L[f'v,{x},{y}'] for x in range(n) for y in range(m))
    if h != list(range(1, N + 1)) or v != list(range(1, N + 1)):
        return False
    lab = {'h': [[L[f'h,{x},{y}'] for y in range(m)] for x in range(n)],
           'v': [[2 * N + 1 - L[f'v,{x},{y}'] for y in range(m)] for x in range(n)]}
    return direct_ok(n, m, lab)


def parity_identity():
    """For n odd and m = 2 (mod 4), N(N+1)/2 is odd, while default types force an even column sum."""
    for n in range(3, 40, 2):
        for m in range(6, 80, 4):
            N = n * m
            require((N * (N + 1) // 2) % 2 == 1, 'parity identity')


def main():
    fam = []
    for b in BASES:
        s = load(b)
        require(supermagic(s), f'base {b["n"]}x{b["m"]} not supermagic')
        structure(s)
        t = s
        while t['m'] < 40:
            t = grow(t)
            require(supermagic(t), f'grown {t["n"]}x{t["m"]} not supermagic')
            structure(t)
        fam.append((b['n'], b['m']))
        print(f'base C_{b["n"]} x C_{b["m"]}: structure ok; grown up to m={t["m"]}: ok')
    require(s0_ok(3, 3, S0_3X3), 'C_3 x C_3 two-type labeling')
    print('C_3 x C_3: two-type labeling ok')
    parity_identity()
    print('default-type parity identity: ok')

    def family(n, m):
        return any(r == n and m >= c0 and (m - c0) % 4 == 0 for r, c0 in fam)

    def covered(n, m):
        a, b = min(n, m), max(n, m)
        return (a, b) == (3, 3) or family(a, b) or family(b, a)

    for n in range(3, 6):
        for m in range(3, MMAX + 1):
            require(covered(n, m), f'C_{n} x C_{m} not covered')
            require(covered(m, n), f'C_{m} x C_{n} not covered')
    for k in range(1, MMAX // 4 + 1):
        require(family(7, 4 * k), f'C_7 x C_{4 * k} not covered')
    # beyond MMAX only the period-4 families are used
    require(all(family(n, m) for n in range(3, 6) for m in range(MMAX - 3, MMAX + 1)), 'tail')
    print(f'every C_n x C_m with min(n, m) <= 5 (3 <= n, m <= {MMAX}) and every C_7 x C_4k is covered')
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
