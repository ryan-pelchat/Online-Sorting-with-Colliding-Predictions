# Online Sorting with Colliding Predictions — Lean 4 Verification

[![Lean 4.19.0](https://img.shields.io/badge/Lean-v4.19.0-blue)](lean-toolchain)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/ryan-pelchat/Online-Sorting-with-Colliding-Predictions/blob/main/notebooks/EECS6111_Colliding_Predictions_Lean.ipynb)
[![Verify Lean 4 Proofs](https://github.com/ryan-pelchat/Online-Sorting-with-Colliding-Predictions/actions/workflows/verify.yml/badge.svg)](https://github.com/ryan-pelchat/Online-Sorting-with-Colliding-Predictions/actions/workflows/verify.yml)

Machine-checked **Lean 4** formalization of Section 2 of *Online Sorting with Colliding Predictions* (EECS 6111, York University) by **Gregory Moroie** and **Ryan Pelchat**.

## Scope

* **Formalized & verified:** All mathematical definitions from Section 1 required to state the model (cyclic linear probing, irrevocability and online causality, minimum-edit repairs, and $c_{\mathrm{rep}}$) and **all five named results of Section 2** (Lemmas 2.1–2.3, Theorems 2.4–2.5), together with the combined exact worst-case ratio $\min\{4k+1, n-1\}$ for arbitrary real-valued streams $x_1, \dots, x_n \in \mathbb{R}$, all $n \ge 2$, and all $0 \le k \le n-1$.
* **Not formalized:** Sections 3 (cost-consistent lower bound and reserve rule) and 4 (integration with Olson's block-based algorithm) are outside the scope of this Lean artifact.

## Proof Structure

```mermaid
flowchart TB
    subgraph UB ["Upper Bound (§2.1–§2.4)"]
        direction TB
        L21["<b>Lemma 2.1 (Rotated Order)</b><br/>Cut after last seat h:<br/>p_t ⪯_h v_t (≤ k backward in ⪯_h)"]
        L22["<b>Lemma 2.2 (Rotation Invariance)</b><br/>Backward displacement count is<br/>invariant under cyclic rotation"]
        BACK["≤ k backward displacements (v_t < q_t)<br/>in the original linear order"]
        L23["<b>Lemma 2.3 (Crossing Balance)</b><br/>For every boundary j ∈ {1, …, n − 1}:<br/>R_j = L_j ≤ k"]
        TRANS["Binary boundary labels: T_j ≤ 1 + 2(L_j + R_j) ≤ 4k + 1<br/>Triangle inequality over gaps + range bound (n − 1)OPT ≤ (n − 1)c_rep"]
        T24["<b>Theorem 2.4 (Upper Bound)</b><br/>C(V) ≤ min{4k + 1, n − 1} · c_rep"]

        L21 --> BACK
        L22 --> BACK
        BACK --> L23
        L23 --> TRANS
        TRANS --> T24
    end

    subgraph TW ["Tightness Witness (§2.5)"]
        direction TB
        W1["<b>Alternating Input (§2.5)</b><br/>First m = min{n, 4k + 2} alternate 0, 1;<br/>swap ≤ k pairs ⇒ sorted Q (c_rep = 1)"]
        W2["<b>Redirect & Induction (§2.5)</b><br/>Redirect k predictions to seat 1:<br/>p_t ≤ t ⇒ v_t = t (m − 1 transitions)"]
        T25["<b>Theorem 2.5 (Tightness)</b><br/>Binary witness (c_rep = 1):<br/>C(V) = min{4k + 1, n − 1}"]

        W1 -->|"k collisions, c_rep = 1"| W2
        W2 -->|"m − 1 unit transitions"| T25
    end

    EXACT["<b>Section 2 Exact Worst-Case Ratio</b> (Lean 4: section_2_exact_ratio)<br/>For all n ≥ 2 and 0 ≤ k ≤ n − 1: sup C(V) / c_rep = min{4k + 1, n − 1}"]

    T24 --> EXACT
    T25 --> EXACT
```

## Proof Map

Every major result in Section 2 maps directly to a declaration in [`CollisionRepair.lean`](CollisionRepair.lean):

| Paper Result | Lean Declaration | Location | Proof Summary |
|---|---|---|---|
| Online irrevocability (§1) | `repair_online` | [`CollisionRepair.lean#L73`](CollisionRepair.lean#L73) | Identical prefix predictions yield identical irrevocable seat assignments. |
| Minimum-edit bound (§1) | `excess_le_errors`, `attainable` | [`CollisionRepair.lean#L146`](CollisionRepair.lean#L146) | At least $k$ predictions must change, and a $k$-edit repair always exists. |
| Benchmark lower bound (§1) | `optimum_le_crep` | [`CollisionRepair.lean#L227`](CollisionRepair.lean#L227) | Every feasible repair spans the stream range, so $\mathrm{OPT} \le c_{\mathrm{rep}}$. |
| **Lemma 2.1** | `lemma_2_1_rotated_order` | [`CollisionRepair.lean#L276`](CollisionRepair.lean#L276) | Every element satisfies $p_t \preceq_h v_t$ in the order cut after the last filled seat $h$. |
| **Lemma 2.2** | `lemma_2_2_rotation_invariance` | [`CollisionRepair.lean#L345`](CollisionRepair.lean#L345) | Moving the first seat to the end cancels one gain and one loss; induction proves rotation invariance. |
| Backward bound (§2.2) | `backwards_le_edits` | [`CollisionRepair.lean#L354`](CollisionRepair.lean#L354) | At most $k$ elements move strictly backward in the original linear order. |
| **Lemma 2.3** | `lemma_2_3_crossings` | [`CollisionRepair.lean#L397`](CollisionRepair.lean#L397) | For every boundary $j$, right-to-left and left-to-right crossings balance: $R_j = L_j \le k$. |
| Transition bound (§2.4) | `transitions_le_four_k` | [`CollisionRepair.lean#L494`](CollisionRepair.lean#L494) | Binary boundary labeling yields $T_j \le 4k + 1$ transitions in $V$. |
| **Theorem 2.4** | `theorem_2_4_exact_upper` | [`CollisionRepair.lean#L598`](CollisionRepair.lean#L598) | $C(V) \le \min\{4k+1, n-1\} c_{\mathrm{rep}}$. |
| **Theorem 2.5** | `theorem_2_5_tightness` | [`CollisionRepair.lean#L811`](CollisionRepair.lean#L811) | Explicit binary witness with $k$ collisions, $c_{\mathrm{rep}} = 1$, and $C(V) = \min\{4k+1, n-1\}$. |
| **Section 2 Exact Ratio** | `section_2_exact_ratio` | [`CollisionRepair.lean#L935`](CollisionRepair.lean#L935) | Combines Theorems 2.4 and 2.5 into the exact worst-case ratio for every admissible $(n, k)$. |

## Notation Mapping

| Paper | Lean | Meaning |
|---|---|---|
| $n$ | `N + 1` | Number of arrivals and array slots ($N = n - 1$ gaps) |
| $t, i, j \in [n]$ | `i : Slot N` (`Fin (N + 1)`) | Zero-based finite index (paper seat $1$ is Lean seat $0$) |
| $p_t, q_t, v_t$ | `p i`, `q i`, `repaired p i` | Raw prediction, offline reference seat, cyclic probing seat |
| $x_t$ | `v i : ℝ` | Real arrival value |
| $Q[j], C(Q)$ | `row v q j`, `cost v q` | Value at seat $j$ and total adjacent-difference cost |
| $k, c_{\mathrm{rep}}$ | `excess p`, `crep v p` | Collision count and minimum-edit repair benchmark |

## How to Verify

### Option 1: Browser (Google Colab — no local installation)

1. Click the **Open in Colab** badge at the top of this README (or upload `notebooks/EECS6111_Colliding_Predictions_Lean.ipynb` to Google Colab with a standard CPU runtime).
2. Run all cells. The notebook downloads the pinned Lean `v4.19.0` toolchain (with SHA-256 verification), fetches precompiled Mathlib `.olean` caches for commit `c44e0c8ee63c`, compiles every proof with `-DwarningAsError=true`, and audits all 29 declarations.

### Option 2: Local Machine (Lake + Lean 4)

Requires [`elan`](https://github.com/leanprover/elan) and Python 3.10+.

```bash
git clone https://github.com/ryan-pelchat/Online-Sorting-with-Colliding-Predictions.git
cd Online-Sorting-with-Colliding-Predictions

# Resolve pinned Mathlib revision and fetch precompiled cache
lake update
lake exe cache get

# Compile CollisionRepair.lean with warnings treated as errors
lake build

# Run full kernel axiom audit + notebook synchronization check
python3 scripts/audit.py
```

Expected output:

```text
Static checks passed (no sorry/admit/axiom; notebook synchronized).
CollisionRepair.lean SHA-256: <digest>
PASS: 29 audited declarations; no unexpected axioms.
All five Section 2 results and the combined exact ratio are verified.
```

## Trust Base & Reproducibility

* **Toolchain:** `leanprover/lean4:v4.19.0` (pinned in [`lean-toolchain`](lean-toolchain))
* **Mathlib:** pinned to commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (`v4.19.0`) in [`lakefile.toml`](lakefile.toml)
* **Compiler flags:** `-DwarningAsError=true`
* **Axioms permitted:** only Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`); verified automatically by [`Audit.lean`](Audit.lean), [`scripts/audit.py`](scripts/audit.py), and GitHub Actions CI ([`.github/workflows/verify.yml`](.github/workflows/verify.yml)). No `sorry`, `admit`, or custom axioms are present.

## Repository Layout

```text
.
├── CollisionRepair.lean                                 # Standalone Lean 4 formalization (Section 1–2)
├── Audit.lean                                           # #print axioms audit over all 29 declarations
├── lakefile.toml                                        # Lake build manifest with pinned Mathlib commit
├── lean-toolchain                                       # Pinned Lean 4.19.0 toolchain
├── scripts/audit.py                                     # Static, sync, and kernel axiom audit runner
├── notebooks/EECS6111_Colliding_Predictions_Lean.ipynb  # Self-contained Colab verification notebook
├── .github/workflows/verify.yml                         # Automated GitHub Actions verification
└── LICENSE                                              # MIT License
```

## Citation

```bibtex
@misc{MP26lean,
  author       = {Gregory Moroie and Ryan Pelchat},
  title        = {Lean 4 Formalization of Online Sorting with Colliding Predictions (Section 2)},
  year         = {2026},
  howpublished = {\url{https://github.com/ryan-pelchat/Online-Sorting-with-Colliding-Predictions}},
  note         = {EECS 6111 companion artifact; Lean~4.19.0, Mathlib commit c44e0c8ee63c}
}
```