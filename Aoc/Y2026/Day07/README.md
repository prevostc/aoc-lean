# Day 7

Each line places a named point: at $(x,y)$, at an offset from $r$, or halfway between $a$ and $b$.
Part 1 asks where `SHOVEL` is; part 2 asks where `X` is, a name that no line defines.

## The model

There is one unknown $p_n \in \mathbb{Q}^2$ per name, and each line is a linear equation:

$$
\begin{array}{lcl}
n \text{ is at } x,y & \longrightarrow & p_n = (x,y) \\
n \text{ is } dx,dy \text{ from } r & \longrightarrow & p_n - p_r = (dx,dy) \\
n \text{ is between } a \text{ and } b & \longrightarrow & 2p_n - p_a - p_b = 0
\end{array}
$$

The answer is the point that every solution gives to the target (the Spec's `Places`):

$$
\mathrm{forced}(n, q) \iff \forall P,\ \big(P \text{ solves all lines}\big) \Rightarrow p_n = q
$$

## Part 1: follow the lines back

Starting from the target, compute each name from one of its lines, with a memo. On the example,
the calls form this tree; the values come back up:

```
SHOVEL = ½ (F + C)                          → (10185, 13797)
├── F  = (9960, 13817)
└── C  = D + (−91, +60)                     → (10410, 13777)
    └── D  = ½ (E + B)                      → (10501, 13717)
        ├── E  = (10379, 13888)
        └── B  = A + (17, −161)             → (10623, 13546)
            └── A  = (10606, 13707)
```

`G is +0,-0 from H` is never read: only the target's ancestors are visited.

A midpoint is accepted only when it is a lattice point:

$$
\frac{p_a + p_b}{2} \in \mathbb{Z}^2 \iff p_a + p_b \equiv (0,0) \pmod 2
$$

otherwise `evalName` gives up and Part 2's method takes over. A name is marked `none` before its
lines are explored, which cuts cycles.

## Part 2: Gauss-Jordan in $\mathbb{Z}$

`X` has no line of its own, so the system has to be solved. It is kept in reduced form, one row
per pivot $w$, over the free names $F$:

$$
d_w\, p_w = k_w + \sum_{v \in F} c_{w,v}\, p_v \qquad d_w \in \mathbb{Z}\setminus\{0\},\ k_w \in \mathbb{Z}^2
$$

Each new line:

1. has its pivots substituted, scaled by $\frac{d}{\gcd}$ instead of divided, so there is no
   $\mathbb{Q}$;
2. gets a new pivot, the name used by the fewest rows;
3. is eliminated from the rows that use that pivot.

Toy run:

| line | rows after it | free |
|---|---|---|
| `M is between X and A` | $2p_M = p_X + p_A$ | $X, A$ |
| `A is at 2,4` | $p_A = (2,4)$, $\ 2p_M = p_X + (2,4)$ | $X$ |
| `M is +1,+1 from B` | $2p_B = p_X + (0,2)$, … | $X$ |
| `B is at 3,3` | $p_X = (6,4)$, $\ 2p_M = (8,8)$, $\ 2p_B = (6,6)$ | none |

**Answer.** Put every free name at the origin:

$$
P^0_v = 0 \ (v \in F), \qquad P^0_w = \frac{k_w}{d_w}
$$

$P^0$ solves the lines. Since `X` is forced, $p_X = P^0_X$.

## The proof

```mermaid
flowchart TD
  R["parse_eq<br/>split ∘ readLine = Spec's splitOn ∘ words"] --> A
  S["subst_val<br/>new eq = λ · old eq, λ ≠ 0"] --> I["add_inv<br/>rows hold ⇔ lines hold"]
  I --> Z["pos0_holds<br/>P⁰ satisfies the rows"]
  Z --> L["locate_ok<br/>forced(X, q) ⇒ locate = q"]
  E["evalName_ok<br/>evalName n = some q ⇒ forced(n, q)"] --> A
  L --> A["answer_ok"]
  C["Spec: consistent"] --> L
  A --> T["part1_correct, part2_correct ✓"]
```

- **`subst_val`**: substitution multiplies the equation by some $\lambda \neq 0$, so its set of
  solutions is unchanged.
- **Existence of a solution**: with no solution, $\mathrm{forced}(X, q)$ would hold for every $q$,
  which contradicts `consistent`.
- **`evalName_ok`**: if every solution fixes $p_a$ and $p_b$, it fixes
  $p_n = \frac{p_a+p_b}{2}$; and $\frac{2m}{2} = m$ in $\mathbb{Q}$ (`two_mul_half`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`. Trusted: `Spec.lean`.

```bash
aoc test 7 && aoc check 7 && aoc bench 7
```
