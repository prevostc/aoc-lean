# Day 8

A seed string grows step by step: step $N$ (counted from 0 here) appends, reversed, the $N+1$
letters starting at index $N$. Part 1 reads `length` letters from `start`; part 2 adds
$10^{14}$ to `start`, far beyond any string that could be built.

## The model: a triangle

With $s$ seed letters, step $N$ appends $N+1$ letters, so before it the string has
$s + T(N)$ letters, where $T(N) = 0 + 1 + \dots + N = \frac{N(N+1)}{2}$. Laid out one row per
step, the appended letters form a triangle (example seed `abcde`, $s = 5$):

```
index   0 1 2 3 4
seed    a b c d e
N=0     a                 5
N=1     c b               6 7
N=2     e d c             8 9 10
N=3     c a e d           11 12 13 14
N=4     e b c a e         15 16 17 18 19
```

Row $N$ is the block $N \dots 2N$ reversed, so the $k$-th letter of row $N$ is a copy:

$$
\mathrm{str}[\,s + T(N) + k\,] = \mathrm{str}[\,2N - k\,] \qquad 0 \le k \le N
$$

## Following the copies back

`charAt` never builds the string. While `idx` is past the seed, it finds the row and offset of
`idx` and jumps to the letter it copies. With $i = \mathrm{idx} - s$:

$$
T(N) \le i \iff (2N+1)^2 \le 8i+1 \iff N \le \frac{\lfloor\sqrt{8i+1}\rfloor - 1}{2}
$$

$$
N = \left\lfloor \frac{\lfloor\sqrt{8i+1}\rfloor - 1}{2} \right\rfloor, \qquad
k = i - T(N), \qquad \mathrm{idx} \leftarrow 2N - k
$$

The example's first password letter (`start` 60, index 59):

| idx | $i$ | $N$ | $k$ | $2N-k$ |
|---:|---:|---:|---:|---:|
| 59 | 54 | 9 | 9 | 9 |
| 9 | 4 | 2 | 1 | 3 |
| 3 | in the seed | | | `d` |

Since $\mathrm{idx} \approx s + N^2/2$ and the source is at most $2N$, each jump takes `idx` to
about $2.8\sqrt{\mathrm{idx}}$: the example's part 2 (index $10^{14}+59$) reaches the seed in
six jumps. The square root is a
`Float` guess `g`, kept only if $g^2 \le n < (g+1)^2$ holds exactly, `Nat.sqrt` otherwise
(`isqrt`); this check is all the proof needs.

`charAt` is well-founded recursion on `idx` (a `while` loop is `partial` in Lean and cannot be
reasoned about), with a guard `src < idx` that always holds when the seed has 2 letters.

## The proof

```mermaid
flowchart TD
  Q["isqrt_spec<br/>isqrt n = ⌊√n⌋"] --> S["sqrt_step<br/>T N ≤ i < T N + N + 1"]
  S --> U["step_unique<br/>one row holds i"]
  U --> J["charAt_jump<br/>charAt (s + T n + k) = charAt (2n − k)"]
  L["ext_length<br/>step n appends n + 1 letters"] --> G
  J --> G["ext_getElem?<br/>(ext seed n)[j] = charAt seed j"]
  G --> P["slice_ext<br/>spec's password = password"]
  R["parse_eq<br/>parse = (seed, start, length)"] --> A
  P --> A["part1_ok, part2_ok"]
  A --> T["part1_correct, part2_correct ✓"]
```

- **`sqrt_step`**: from $m = \lfloor\sqrt{8i+1}\rfloor$ and $N = \frac{m-1}{2}$,
  $(2N+1)^2 \le m^2 \le 8i+1 < (m+1)^2 \le (2N+3)^2$, and
  $(2N+1)^2 = 8\,T(N) + 1$.
- **`ext_length`**: step $n$ copies its $n+1$ letters only if the string already has
  $2n+1$; with $s \ge 2$, $s + T(n) \ge 2n+1$ (`two_le_T`). This is the Spec's `two_letters`.
- **`ext_getElem?`**: induction on the number of steps. Letters already there keep their index;
  a new letter at $s + T(n) + k$ is the old letter at $2n-k$, which `charAt_jump` also gives.
- **Spec's `∃ n`**: $n = \mathrm{start} + \mathrm{length}$ steps are long enough, since
  $T(n) \ge n$.
- **Glue**: the Spec's local `slice`, `step` and `extended` are `slice`, `step` and `ext` in
  `Proofs.lean` by definition; `from_proofs` would not build if they differed.

Axioms: `propext`, `Classical.choice`, `Quot.sound`. Trusted: `Spec.lean`.

```bash
aoc test 8 && aoc check 8 && aoc bench 8
```
