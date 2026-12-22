import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
namespace CollisionRepair


abbrev Slot (N : ℕ) := Fin (N + 1)
abbrev Assignment (N : ℕ) := Equiv.Perm (Slot N)
variable {N : ℕ}

def cw (p j : Slot N) : ℕ :=
  if p ≤ j then j.val - p.val else (N + 1 - p.val) + j.val

/-- Indices from i onward are a bookkeeping list of unused seats. -/
def best (i p : Slot N) (a : Assignment N) :
    {t : Slot N // i ≤ t ∧ ∀ j, i ≤ j → cw p (a t) ≤ cw p (a j)} := by
  let tail := univ.filter (fun t : Slot N => i ≤ t)
  have hn : tail.Nonempty := ⟨i, by simp [tail]⟩
  let winners := tail.filter (fun t => ∀ j : Slot N, i ≤ j → cw p (a t) ≤ cw p (a j))
  have hw : winners.Nonempty := by
    obtain ⟨t, ht, h⟩ := exists_min_image tail (fun j => cw p (a j)) hn
    exact ⟨t, mem_filter.mpr ⟨ht, fun j hj => h j (by simpa [tail] using hj)⟩⟩
  let t := winners.min' hw
  have ht := mem_filter.mp (winners.min'_mem hw)
  exact ⟨t, (mem_filter.mp ht.1).2, ht.2⟩

def step (a : Assignment N) (i p : Slot N) : Assignment N :=
  (Equiv.swap i (best i p a).val).trans a

def state (p : Slot N → Slot N) : ℕ → Assignment N
  | 0 => Equiv.refl _
  | k + 1 => if hk : k < N + 1 then
      step (state p k) ⟨k, hk⟩ (p ⟨k, hk⟩)
    else state p k

def repaired (p : Slot N → Slot N) := state p (N + 1)

theorem committed (a : Assignment N) (s p j : Slot N) (hj : j < s) :
    step a s p j = a j := by
  have h2 : j ≠ (best s p a).val := ne_of_lt (lt_of_lt_of_le hj (best s p a).property.1)
  simp [step, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj) h2]

theorem stable (p : Slot N → Slot N) (j : Slot N) {m k : ℕ}
    (hj : j.val < m) (h : m ≤ k) : state p k j = state p m j := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    by_cases hk : k < N + 1
    · simp only [state, dif_pos hk]
      exact (committed _ _ _ j (show j.val < k by omega)).trans ih
    · simpa [state, hk] using ih

theorem state_prefix (p q : Slot N → Slot N) (k : ℕ)
    (h : ∀ j : Slot N, j.val < k → p j = q j) : state p k = state q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old := ih (fun j hj => h j (by omega))
    by_cases hk : k < N + 1
    · simp only [state, dif_pos hk, old, h ⟨k,hk⟩ (by simp)]
    · simp [state, hk, old]

/-- Two streams that agree through arrival i issue the same virtual seat for i. -/
theorem repair_online (p q : Slot N → Slot N) (i : Slot N)
    (h : ∀ j, j ≤ i → p j = q j) : repaired p i = repaired q i := by
  have hs := state_prefix p q (i.val+1) (fun j hj => h j (Nat.le_of_lt_succ hj))
  unfold repaired
  rw [stable p i (Nat.lt_succ_self _) (Nat.succ_le_of_lt i.isLt),
      stable q i (Nat.lt_succ_self _) (Nat.succ_le_of_lt i.isLt), hs]

/-- Distance walked on a row from its first seat to seat k. -/
noncomputable def walk (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => walk x k + |x (k+1) - x k|

def slot (N k : ℕ) : Slot N := ⟨min k N, by omega⟩
@[simp] theorem slot_val (i : Slot N) : slot N i.val = i := by
  apply Fin.ext
  exact min_eq_left (by omega)

def extend (x : Slot N → ℝ) (k : ℕ) := x (slot N k)
noncomputable def lengthOf (x : Slot N → ℝ) := walk (extend x) N
noncomputable def pos (x : Slot N → ℝ) (i : Slot N) := walk (extend x) i.val

theorem walk_span (x : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    |x b - x a| ≤ walk x b - walk x a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have ht := abs_add_le (x (j+1) - x j) (x j - x a)
    rw [sub_add_sub_cancel] at ht
    simp only [walk]
    linarith

theorem walk_mono (x : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    walk x a ≤ walk x b := by
  have hh := walk_span x h
  linarith [abs_nonneg (x b - x a)]

theorem pos_mono (x : Slot N → ℝ) {a b : Slot N} (h : a ≤ b) :
    pos x a ≤ pos x b := walk_mono _ h

theorem pos_bounds (x : Slot N → ℝ) (i : Slot N) :
    0 ≤ pos x i ∧ pos x i ≤ lengthOf x := by
  exact ⟨walk_mono _ (Nat.zero_le i.val), walk_mono _ (Nat.le_of_lt_succ i.isLt)⟩

theorem span (x : Slot N → ℝ) {a b : Slot N} (h : a ≤ b) :
    |x b - x a| ≤ pos x b - pos x a := by
  simpa [pos, extend] using walk_span (extend x) (show a.val ≤ b.val from h)

theorem diameter (x : Slot N → ℝ) (a b : Slot N) :
    |x a - x b| ≤ lengthOf x := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm]
    linarith [span x h, (pos_bounds x a).1, (pos_bounds x b).2]
  · linarith [span x h, (pos_bounds x b).1, (pos_bounds x a).2]

def row (v : Slot N → ℝ) (a : Assignment N) (j : Slot N) := v (a.symm j)
noncomputable def cost (v : Slot N → ℝ) (a : Assignment N) := lengthOf (row v a)
def errors (p : Slot N → Slot N) (q : Assignment N) :=
  (univ.filter (fun i => p i ≠ q i)).card

noncomputable def optimum (v : Slot N → ℝ) :=
  univ.sup' univ_nonempty v - univ.inf' univ_nonempty v

/-- Extra requests beyond the first one at each represented seat. -/
def excess (p : Slot N → Slot N) := N+1 - (univ.image p).card

def matchedItems (p : Slot N → Slot N) (q : Assignment N) :=
  univ.filter (fun i => p i = q i)

theorem count_all (p : Slot N → Slot N) (q : Assignment N) :
    (matchedItems p q).card + errors p q = N+1 := by
  simpa [matchedItems, errors] using
    (filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => p i = q i))

theorem excess_le_errors (p : Slot N → Slot N) (q : Assignment N) : excess p ≤ errors p q := by
  have h : (matchedItems p q).card ≤ (univ.image p).card := by
    apply card_le_card_of_injOn q
    · intro i hi
      rw [← (mem_filter.mp hi).2]
      exact mem_image_of_mem p (mem_univ i)
    · exact q.injective.injOn
  have hh := count_all p q
  unfold excess
  omega

theorem attainable (p : Slot N → Slot N) : ∃ q : Assignment N, errors p q = excess p := by
  classical
  let labels := univ.image p
  let pick := Function.invFun p
  have keep (j : Slot N) (hj : j ∈ labels) : p (pick j) = j := by
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    exact Function.invFun_eq ⟨i,hi⟩
  have inj : Set.InjOn pick labels := by
    intro i hi j hj he
    rw [← keep i hi, ← keep j hj, he]
  obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq (t := (univ : Finset (Slot N)))
    (by simp) (subset_univ (labels.image pick)) inj
  let inv : Assignment N := g.trans (Equiv.subtypeUnivEquiv (fun i : Slot N => mem_univ i))
  let q := inv.symm
  have kept (j : Slot N) (hj : j ∈ labels) : inv j ∈ matchedItems p q := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have he : inv j = pick j := hg j hj
    change p (inv j) = inv.symm (inv j)
    rw [inv.symm_apply_apply, he, keep j hj]
  have hcount := card_le_card_of_injOn inv kept inv.injective.injOn
  have hall := count_all p q
  have hlo := excess_le_errors p q
  refine ⟨q, ?_⟩
  change labels.card ≤ (matchedItems p q).card at hcount
  change errors p q = N+1-labels.card
  change N+1-labels.card ≤ errors p q at hlo
  omega

/-- Cheapest feasible row among the repairs with the fewest changed labels. -/
theorem best_exists (v : Slot N → ℝ) (p : Slot N → Slot N) :
    ∃ z : Assignment N, errors p z = excess p ∧ ∀ q : Assignment N, errors p q = excess p →
      cost v z ≤ cost v q := by
  let candidates := univ.filter (fun q : Assignment N => errors p q = excess p)
  have hn : candidates.Nonempty := by
    obtain ⟨q,h⟩ := attainable p
    exact ⟨q, mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨z,hz,least⟩ := exists_min_image candidates (cost v) hn
  exact ⟨z, (mem_filter.mp hz).2, fun q hq => least q (mem_filter.mpr ⟨mem_univ _,hq⟩)⟩

noncomputable def cheapest (v : Slot N → ℝ) (p : Slot N → Slot N) : Assignment N :=
  Classical.choose (best_exists v p)

theorem cheapest_spec (v : Slot N → ℝ) (p : Slot N → Slot N) :
    errors p (cheapest v p) = excess p ∧ ∀ q : Assignment N, errors p q = excess p →
    cost v (cheapest v p) ≤ cost v q := Classical.choose_spec (best_exists v p)

/-- Every arrangement must span the smallest and largest values. -/
theorem optimum_le_cost (v : Slot N → ℝ) (q : Assignment N) :
    optimum v ≤ cost v q := by
  classical
  obtain ⟨a, _, ha⟩ := exists_max_image (univ : Finset (Slot N)) v univ_nonempty
  obtain ⟨b, _, hb⟩ := exists_min_image (univ : Finset (Slot N)) v univ_nonempty
  have hmax : univ.sup' univ_nonempty v = v a := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i hi => ha i hi)
    · exact Finset.le_sup' v (mem_univ a)
  have hmin : univ.inf' univ_nonempty v = v b := by
    apply le_antisymm
    · exact Finset.inf'_le v (mem_univ b)
    · exact Finset.le_inf' _ _ (fun i hi => hb i hi)
  unfold optimum cost
  rw [hmax, hmin]
  have h := diameter (row v q) (q a) (q b)
  simp [row] at h
  exact (le_abs_self _).trans h

noncomputable def crep (v : Slot N → ℝ) (p : Slot N → Slot N) : ℝ :=
  cost v (cheapest v p)

theorem optimum_le_crep (v : Slot N → ℝ) (p : Slot N → Slot N) :
    optimum v ≤ crep v p := optimum_le_cost v _

theorem swap_tail (i t j : Slot N) (ht : i ≤ t) (hj : i ≤ j) :
    i ≤ Equiv.swap i t j := by
  rw [Equiv.swap_apply_def]
  split <;> first | assumption | split <;> first | assumption | exact le_rfl

theorem state_greedy (p : Slot N → Slot N) (k : ℕ) :
    ∀ i j : Slot N, i.val < k → i ≤ j →
      cw (p i) (state p k i) ≤ cw (p i) (state p k j) := by
  induction k with
  | zero => intro i j h; omega
  | succ k ih =>
    intro i j hi hij
    by_cases hk : k < N + 1
    · let s : Slot N := ⟨k, hk⟩
      let a := state p k
      let t := best s (p s) a
      simp only [state, dif_pos hk, step, Equiv.trans_apply]
      change cw (p i) (a (Equiv.swap s t.val i)) ≤ cw (p i) (a (Equiv.swap s t.val j))
      by_cases his : i = s
      · subst i
        rw [Equiv.swap_apply_left]
        exact t.property.2 _ (swap_tail s t.val j t.property.1 hij)
      · have hlt : i.val < k := by
          have hn : i.val ≠ k := fun h => his (Fin.ext h)
          omega
        have ht : s ≤ t.val := t.property.1
        have hne : i ≠ t.val := by
          intro he
          have hh : k ≤ i.val := he ▸ ht
          omega
        rw [Equiv.swap_apply_of_ne_of_ne his hne]
        apply ih i _ hlt
        rw [Equiv.swap_apply_def]
        have hle : i ≤ s := Nat.le_of_lt hlt
        split <;> first | exact le_trans hle ht | split <;> assumption
    · simp only [state, dif_neg hk]
      exact ih i j (by omega) hij

theorem no_pass_last (p : Slot N → Slot N) (i : Slot N) :
    cw (p i) (repaired p i) ≤ cw (p i) (repaired p (Fin.last N)) :=
  state_greedy p (N + 1) i (Fin.last N) i.isLt (Fin.le_last i)

/-- Zero-based rank in the order immediately after h: h+1,…,N,0,…,h. -/
def rotatedRank (h i : Slot N) : ℕ :=
  if h < i then i.val - (h.val + 1) else N - h.val + i.val

theorem lemma_2_1_rotated_order (p : Slot N → Slot N) (i : Slot N) :
    rotatedRank (repaired p (Fin.last N)) (p i) ≤
      rotatedRank (repaired p (Fin.last N)) (repaired p i) := by
  let h := repaired p (Fin.last N)
  let a := p i
  let b := repaired p i
  have hn : cw a b ≤ cw a h := no_pass_last p i
  unfold cw at hn
  change rotatedRank h a ≤ rotatedRank h b
  unfold rotatedRank
  split_ifs at hn ⊢ <;> simp only [Fin.le_def, Fin.lt_def] at * <;> omega

/-- The position occupied by the same item in V as in Q. -/
def displacement (q v : Assignment N) : Assignment N := q.symm.trans v

theorem displacement_apply (q v : Assignment N) (i : Slot N) :
    displacement q v (q i) = v i := by simp [displacement]

/-- Integer indicators make the rotation accounting especially simple. -/
def indicator (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

def backwards (q v : Assignment N) : ℤ :=
  ∑ i, indicator (v i < q i)

def rotatedBackwards (h : Slot N) (q v : Assignment N) : ℤ :=
  ∑ i, indicator (rotatedRank h (v i) < rotatedRank h (q i))

/-- Cut before position s: ranks s,…,N,0,…,s-1.
    s=N+1 gives the original linear order again. -/
def rankAtCut (s : ℕ) (a : Slot N) : ℕ :=
  if s ≤ a.val then a.val-s else N+1-s+a.val

def backwardAtCut (s : ℕ) (q v : Assignment N) : ℤ :=
  ∑ i, indicator (rankAtCut s (v i) < rankAtCut s (q i))

/-- Move the first position s to the end.
    The item occupying s in Q gains one; the item occupying s in V
    loses one. If it is the same item, both terms are one and cancel. -/
theorem move_first_indicator (s : ℕ) (hs : s ≤ N) (a b : Slot N) :
    indicator (rankAtCut (s+1) b < rankAtCut (s+1) a) =
      indicator (rankAtCut s b < rankAtCut s a) +
        indicator (a.val=s) - indicator (b.val=s) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold rankAtCut indicator
  split_ifs <;> omega

/-- Exactly one item occupies s in each feasible arrangement.
    Sum the gain and loss of the previous lemma: they cancel. -/
theorem move_first_invariance (s : ℕ) (hs : s ≤ N) (q v : Assignment N) :
    backwardAtCut (s+1) q v = backwardAtCut s q v := by
  unfold backwardAtCut
  simp_rw [move_first_indicator s hs]
  rw [sum_sub_distrib, sum_add_distrib,
    Equiv.sum_comp q (fun j : Slot N => indicator (j.val=s)),
    Equiv.sum_comp v (fun j : Slot N => indicator (j.val=s))]
  ring

/-- Repeating the step realizes any cyclic rotation. -/
theorem repeated_rotation (s : ℕ) (hs : s ≤ N+1) (q v : Assignment N) :
    backwardAtCut s q v = backwards q v := by
  induction s with
  | zero =>
    unfold backwardAtCut backwards rankAtCut
    simp only [Nat.zero_le, if_true, Nat.sub_zero]
    rfl
  | succ s ih =>
    rw [move_first_invariance s (by omega), ih (by omega)]

theorem lemma_2_2_rotation_invariance (h : Slot N) (q v : Assignment N) :
    rotatedBackwards h q v = backwards q v := by
  have hr (a : Slot N) : rotatedRank h a = rankAtCut (h.val+1) a := by
    unfold rotatedRank rankAtCut
    split_ifs <;> simp only [Fin.lt_def] at * <;> omega
  unfold rotatedBackwards
  simp_rw [hr]
  exact repeated_rotation (h.val+1) (by omega) q v

theorem backwards_le_edits (p : Slot N → Slot N) (q : Assignment N) :
    backwards q (repaired p) ≤ (errors p q : ℤ) := by
  rw [← lemma_2_2_rotation_invariance (repaired p (Fin.last N))]
  unfold rotatedBackwards errors
  have hterm (i : Slot N) :
      indicator (rotatedRank (repaired p (Fin.last N)) (repaired p i) <
        rotatedRank (repaired p (Fin.last N)) (q i)) ≤ indicator (p i ≠ q i) := by
    have hh := lemma_2_1_rotated_order p i
    by_cases he : p i = q i
    · rw [he] at hh
      simp [indicator, he, not_lt_of_ge hh]
    · simp only [indicator, if_pos he]
      split <;> omega
  have hsum := sum_le_sum (s := univ) (fun i _ => hterm i)
  calc
    _ ≤ ∑ i, indicator (p i ≠ q i) := hsum
    _ = _ := by unfold indicator; rw [sum_boole]

def crossingsLeft (j : Slot N) (q v : Assignment N) : ℤ :=
  ∑ i, indicator (v i ≤ j ∧ j < q i)

def crossingsRight (j : Slot N) (q v : Assignment N) : ℤ :=
  ∑ i, indicator (q i ≤ j ∧ j < v i)

theorem crossing_indicator (j a b : Slot N) :
    indicator (a ≤ j ∧ j < b) - indicator (b ≤ j ∧ j < a) =
      indicator (a ≤ j) - indicator (b ≤ j) := by
  unfold indicator
  split_ifs <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega

theorem crossing_balance (j : Slot N) (q v : Assignment N) :
    crossingsLeft j q v = crossingsRight j q v := by
  have h : (∑ i : Slot N, (indicator (v i ≤ j ∧ j < q i) - indicator (q i ≤ j ∧ j < v i))) =
      ∑ i : Slot N, (indicator (v i ≤ j) - indicator (q i ≤ j)) := by
    apply sum_congr rfl
    intro i _
    exact crossing_indicator j (v i) (q i)
  rw [sum_sub_distrib, sum_sub_distrib,
    Equiv.sum_comp v (fun a => indicator (a ≤ j)),
    Equiv.sum_comp q (fun a => indicator (a ≤ j)), sub_self] at h
  unfold crossingsLeft crossingsRight
  omega

theorem lemma_2_3_crossings (p : Slot N → Slot N) (q : Assignment N) (j : Slot N) :
    crossingsRight j q (repaired p) = crossingsLeft j q (repaired p) ∧
    crossingsLeft j q (repaired p) ≤ (errors p q : ℤ) := by
  refine ⟨(crossing_balance j q (repaired p)).symm, ?_⟩
  have hterm (i : Slot N) :
      indicator (repaired p i ≤ j ∧ j < q i) ≤ indicator (repaired p i < q i) := by
    unfold indicator
    split_ifs <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega
  exact (sum_le_sum (s := univ) (fun i _ => hterm i)).trans (backwards_le_edits p q)

/-- A real-valued 0/1 indicator; real counts can be multiplied by real gaps. -/
def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem bit_nonneg (P : Prop) [Decidable P] : 0 ≤ bit P := by
  unfold bit
  split <;> norm_num

theorem bit_le_one (P : Prop) [Decidable P] : bit P ≤ 1 := by
  unfold bit
  split <;> norm_num

theorem bit_cast (P : Prop) [Decidable P] : bit P = (indicator P : ℝ) := by
  unfold bit indicator
  split <;> norm_num

/-- T_j: number of adjacent pairs with different binary labels. -/
def transitions (L : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, bit (L i ≠ L (i+1))

/-- Keep the labels attached to the items; read them in the virtual row.
    true represents label 0 (the reference seat is on the left). -/
def boundaryLabels (q v : Assignment N) (j : ℕ) (i : ℕ) : Bool :=
  decide ((q (v.symm (slot N i))).val ≤ j)

def referenceLabels (j i : ℕ) : Bool := decide (i ≤ j)

/-- The reference labels are zeros followed by ones: exactly one transition
    for a genuine boundary j < N. -/
theorem reference_transitions (j N : ℕ) :
    transitions (referenceLabels j) N = if j < N then 1 else 0 := by
  induction N with
  | zero => simp [transitions]
  | succ N ih =>
    rw [transitions, sum_range_succ, ← transitions, ih]
    unfold referenceLabels bit
    split_ifs <;> simp_all <;> omega

/-- Changing either endpoint of an edge can create at most one new transition. -/
theorem edge_label_change (a b a' b' : Bool) :
    bit (a' ≠ b') ≤ bit (a ≠ b) + bit (a' ≠ a) + bit (b' ≠ b) := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> norm_num [bit]

/-- Each changed entry affects at most two edges. Endpoint accounting is
    explicit so induction does not count any edge twice accidentally. -/
theorem label_change_count (L R : ℕ → Bool) (n : ℕ) :
    transitions L n + bit (L 0 ≠ R 0) + bit (L n ≠ R n) ≤
      transitions R n + 2 * ∑ i ∈ range (n+1), bit (L i ≠ R i) := by
  induction n with
  | zero => simp [transitions]; ring_nf; rfl
  | succ n ih =>
    have h := edge_label_change (R n) (R (n+1)) (L n) (L (n+1))
    have hs (F : ℕ → Bool) : transitions F (n+1) = transitions F n + bit (F n ≠ F (n+1)) := by
      unfold transitions
      rw [sum_range_succ]
    rw [hs L, hs R, sum_range_succ (n := n+1)]
    linarith

theorem transitions_le_hamming (L R : ℕ → Bool) (n : ℕ) :
    transitions L n ≤ transitions R n + 2 * ∑ i ∈ range (n+1), bit (L i ≠ R i) := by
  have h := label_change_count L R n
  linarith [bit_nonneg (L 0 ≠ R 0), bit_nonneg (L n ≠ R n)]

/-- At a seat i the reference label is different from its actual label
    exactly when the item crossed the boundary in one direction. -/
theorem mismatch_crossings (q v : Assignment N) (j : Slot N) :
    (∑ i ∈ range (N+1), bit (boundaryLabels q v j.val i ≠ referenceLabels j.val i)) =
      (crossingsLeft j q v : ℝ) + (crossingsRight j q v : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [boundaryLabels, referenceLabels, slot_val]
  rw [← Equiv.sum_comp v (fun i : Slot N =>
    bit (decide ((q (v.symm i)).val ≤ j.val) ≠ decide (i.val ≤ j.val)))]
  simp only [Equiv.symm_apply_apply]
  have he (i : Slot N) :
      bit (decide ((q i).val ≤ j.val) ≠ decide ((v i).val ≤ j.val)) =
        (indicator (v i ≤ j ∧ j < q i) : ℝ) + (indicator (q i ≤ j ∧ j < v i) : ℝ) := by
    by_cases hq : q i ≤ j <;> by_cases hv : v i ≤ j
    all_goals
      have hq' : ((q i).val ≤ j.val) ↔ q i ≤ j := Iff.rfl
      have hv' : ((v i).val ≤ j.val) ↔ v i ≤ j := Iff.rfl
      simp [bit, indicator, hq', hv', hq, hv, not_lt_of_ge, lt_of_not_ge]
  simp_rw [he]
  rw [sum_add_distrib]
  unfold crossingsLeft crossingsRight
  push_cast
  rfl

/-- The key step of §2.4, using precisely Lemma 2.3. -/
theorem transitions_le_four_k (p : Slot N → Slot N) (q : Assignment N)
    (j : Slot N) (hj : j.val < N) :
    transitions (boundaryLabels q (repaired p) j.val) N ≤
      1 + 4 * (errors p q : ℝ) := by
  have h := transitions_le_hamming (boundaryLabels q (repaired p) j.val)
    (referenceLabels j.val) N
  rw [reference_transitions, if_pos hj, mismatch_crossings] at h
  obtain ⟨hbalance, hleft⟩ := lemma_2_3_crossings p q j
  have hleft' : (crossingsLeft j q (repaired p) : ℝ) ≤ (errors p q : ℝ) := by exact_mod_cast hleft
  have hright' : (crossingsRight j q (repaired p) : ℝ) =
      (crossingsLeft j q (repaired p) : ℝ) := by exact_mod_cast hbalance
  linarith

def gap (x : ℕ → ℝ) (j : ℕ) : ℝ := |x (j+1)-x j|

theorem walk_sum (x : ℕ → ℝ) (n : ℕ) :
    walk x n = ∑ j ∈ range n, gap x j := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk, ih, sum_range_succ, gap]

theorem prefix_gap_sum (x : ℕ → ℝ) (b n : ℕ) (hb : b ≤ n) :
    (∑ j ∈ range n, (if j < b then gap x j else 0)) = walk x b := by
  rw [walk_sum]
  calc
    _ = ∑ j ∈ range b, (if j < b then gap x j else 0) := by
      symm
      apply sum_subset (range_mono hb)
      intro j _ hj
      simp [show ¬ j < b from by simpa using hj]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      simp [mem_range.mp hj]

/-- Sum of gaps separating reference seats a and b. -/
theorem interval_gap_sum (x : ℕ → ℝ) (a b n : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    (∑ j ∈ range n, bit (decide (a ≤ j) ≠ decide (b ≤ j)) * gap x j) =
      walk x b - walk x a := by
  rw [← prefix_gap_sum x b n hb, ← prefix_gap_sum x a n (hab.trans hb), ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases ha : a ≤ j <;> by_cases hb' : b ≤ j
  all_goals
    simp [bit, ha, hb', not_lt_of_ge, lt_of_not_ge] <;> try omega

/-- Triangle inequality on the reference path, exactly restricted to
    those boundaries at which the two item labels disagree. -/
theorem two_seat_gap_bound (x : Slot N → ℝ) (a b : Slot N) :
    |x b-x a| ≤ ∑ j ∈ range N,
      bit (decide (a.val ≤ j) ≠ decide (b.val ≤ j)) * gap (extend x) j := by
  rcases le_total a b with h | h
  · rw [interval_gap_sum (extend x) a.val b.val N h (by omega)]
    exact span x h
  · have hswap : (∑ j ∈ range N, bit (decide (a.val ≤ j) ≠ decide (b.val ≤ j)) * gap (extend x) j) =
      ∑ j ∈ range N, bit (decide (b.val ≤ j) ≠ decide (a.val ≤ j)) * gap (extend x) j := by
      apply sum_congr rfl
      intro j _
      cases ha : decide (a.val ≤ j) <;> cases hb : decide (b.val ≤ j) <;> simp [bit]
    rw [hswap, interval_gap_sum (extend x) b.val a.val N h (by omega), abs_sub_comm]
    exact span x h

/-- Sum the triangle inequalities over the adjacent pairs of V, then
    exchange the finite sums. Every gap is counted exactly T_j times. -/
theorem weighted_transition_bound (v : Slot N → ℝ) (q out : Assignment N) :
    cost v out ≤ ∑ j ∈ range N,
      transitions (boundaryLabels q out j) N * gap (extend (row v q)) j := by
  unfold cost lengthOf
  rw [walk_sum]
  have hedges (i : ℕ) :
      gap (extend (row v out)) i ≤
        ∑ j ∈ range N, bit (boundaryLabels q out j i ≠ boundaryLabels q out j (i+1)) *
          gap (extend (row v q)) j := by
    let a := q (out.symm (slot N i))
    let b := q (out.symm (slot N (i+1)))
    have h := two_seat_gap_bound (row v q) a b
    simpa [gap, extend, row, a, b, boundaryLabels] using h
  calc
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N,
      bit (boundaryLabels q out j i ≠ boundaryLabels q out j (i+1)) *
        gap (extend (row v q)) j :=
      sum_le_sum (fun i _ => hedges i)
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, transitions]

/-- Every row has N jumps and each costs at most the range. -/
theorem row_robust (v : Slot N → ℝ) (q : Assignment N) :
    cost v q ≤ (N : ℝ) * optimum v := by
  have gap (a b : Slot N) : |v a - v b| ≤ optimum v := by
    unfold optimum
    have hi (i : Slot N) := Finset.le_sup' v (mem_univ i)
    have lo (i : Slot N) := Finset.inf'_le v (mem_univ i)
    exact abs_le.mpr ⟨by linarith [hi b, lo a], by linarith [hi a, lo b]⟩
  have bound (k : ℕ) : walk (extend (row v q)) k ≤ (k : ℝ) * optimum v := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      simp only [walk, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (gap _ _)
  exact bound N

/-- Theorem 2.4: the direct proof from the manuscript. No potentials,
    no perturbation inequality on real-valued rows. -/
theorem theorem_2_4_exact_upper (v : Slot N → ℝ) (p : Slot N → Slot N) :
    cost v (repaired p) ≤ min (4 * (excess p : ℝ) + 1) (N : ℝ) * crep v p := by
  let q := cheapest v p
  have he : errors p q = excess p := (cheapest_spec v p).1
  have hweighted := weighted_transition_bound v q (repaired p)
  have hsum : (∑ j ∈ range N, transitions (boundaryLabels q (repaired p) j) N *
      gap (extend (row v q)) j) ≤ (4*(excess p : ℝ)+1)*crep v p := by
    have hterm (j : ℕ) (hj : j ∈ range N) :
        transitions (boundaryLabels q (repaired p) j) N * gap (extend (row v q)) j ≤
        (4*(excess p : ℝ)+1) * gap (extend (row v q)) j := by
      let j' : Slot N := ⟨j, by have := mem_range.mp hj; omega⟩
      have ht := transitions_le_four_k p q j' (mem_range.mp hj)
      rw [he] at ht
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc
      _ ≤ ∑ j ∈ range N, (4*(excess p : ℝ)+1) * gap (extend (row v q)) j :=
        sum_le_sum hterm
      _ = _ := by rw [← mul_sum, ← walk_sum]; rfl
  have h1 := hweighted.trans hsum
  have h2 := (row_robust v (repaired p)).trans
    (mul_le_mul_of_nonneg_left (optimum_le_crep v p) (Nat.cast_nonneg N))
  rcases le_total (4 * (excess p : ℝ) + 1) (N : ℝ) with hle | hle
  · simpa [min_eq_left hle] using h1
  · simpa [min_eq_right hle] using h2

/-- Binary input: alternate on the first m seats, then use ones. -/
def tightValue (m i : ℕ) : ℝ :=
  if i < m ∧ i % 2 = 0 then 0 else 1

/-- Exchange the early ones with the late zeros, in order.
    Both sets have floor(j/2) members, j = ceil(m/2). -/
def sortSwap (m i : ℕ) : ℕ :=
  let j := (m+1)/2
  let d := 2*((j+1)/2)-1
  if i < j ∧ i % 2 = 1 then i+d
  else if j ≤ i ∧ i < m ∧ i % 2 = 0 then i-d
  else i

theorem swap_bounds (m n i : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hi : i < n) :
    sortSwap m i < n := by
  unfold sortSwap
  dsimp
  split_ifs <;> omega

theorem swap_involutive (m i : ℕ) (hm : 2 ≤ m) :
    sortSwap m (sortSwap m i) = i := by
  unfold sortSwap
  dsimp
  split_ifs <;> omega

def sortedAssignment (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ N+1) : Assignment N where
  toFun i := ⟨sortSwap m i.val, swap_bounds m (N+1) i.val hm hmn i.isLt⟩
  invFun i := ⟨sortSwap m i.val, swap_bounds m (N+1) i.val hm hmn i.isLt⟩
  left_inv i := Fin.ext (swap_involutive m i.val hm)
  right_inv i := Fin.ext (swap_involutive m i.val hm)

theorem swap_sorts (m i : ℕ) (hm : 2 ≤ m) :
    tightValue m (sortSwap m i) = (if i < (m+1)/2 then 0 else 1 : ℝ) := by
  unfold sortSwap tightValue
  dsimp
  split_ifs <;> first | rfl | exfalso; omega

/-- Exactly floor(j/2) odd zero-based positions among the first j seats.
    Each corresponds to an early one exchanged with a late zero. -/
theorem early_ones_card (j : ℕ) (hj : j ≤ N+1) :
    (univ.filter (fun i : Slot N => i.val < j ∧ i.val % 2 = 1)).card = j/2 := by
  let E := univ.filter (fun i : Slot N => i.val < j ∧ i.val % 2 = 1)
  have he (i : Slot N) : i ∈ E ↔ i.val < j ∧ i.val % 2 = 1 := by simp [E]
  let f : Slot N → ℕ := fun i => i.val/2
  have h : E.image f = range (j/2) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hh := (he i).mp hi
      exact mem_range.mpr (by dsimp [f]; omega)
    · intro ha
      have hbound := mem_range.mp ha
      let i : Slot N := ⟨2*a+1,by omega⟩
      exact mem_image.mpr ⟨i,(he i).mpr (by dsimp [i]; omega),by dsimp [f,i]; omega⟩
  have hinj : Set.InjOn f E := by
    intro a ha b hb hab
    have h1 := (he a).mp ha
    have h2 := (he b).mp hb
    apply Fin.ext
    dsimp [f] at hab
    omega
  rw [← card_image_of_injOn hinj,h,card_range]

/-- A binary stream containing both endpoints has OPT=1. -/
theorem binary_optimum (v : Slot N → ℝ)
    (hb : ∀ i, v i=0 ∨ v i=1) (a b : Slot N) (ha : v a=0) (hB : v b=1) :
    optimum v = 1 := by
  have hmax : univ.sup' univ_nonempty v = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => by rcases hb i with h|h <;> simp [h])
    · rw [← hB]
      exact Finset.le_sup' v (mem_univ b)
  have hmin : univ.inf' univ_nonempty v = 0 := by
    apply le_antisymm
    · rw [← ha]
      exact Finset.inf'_le v (mem_univ a)
    · exact Finset.le_inf' _ _ (fun i _ => by rcases hb i with h|h <;> simp [h])
  unfold optimum
  rw [hmax,hmin,sub_zero]

/-- Redirect exactly k arrivals (not the first one) to the first seat. -/
theorem redirect_counts (q : Assignment N) (D : Finset (Slot N))
    (h0 : (0 : Slot N) ∉ D) (hq0 : q 0 = 0) :
    let p := fun i => if i ∈ D then 0 else q i
    errors p q = D.card ∧ excess p = D.card := by
  classical
  dsimp only
  have hne (i : Slot N) : (if i ∈ D then (0 : Slot N) else q i) ≠ q i ↔ i ∈ D := by
    by_cases hi : i ∈ D
    · have hn : q i ≠ 0 := by
        intro he
        have eq := q.injective (he.trans hq0.symm)
        exact h0 (eq ▸ hi)
      simp [hi, hn, Ne.symm hn]
    · simp [hi]
  have himg : univ.image (fun i => if i ∈ D then (0 : Slot N) else q i) =
      (univ \ D).image q := by
    ext j
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp h
      by_cases hd : i ∈ D
      · simp [hd] at hi
        subst j
        exact mem_image.mpr ⟨0, by simp [h0], hq0⟩
      · exact mem_image.mpr ⟨i, by simp [hd], by simpa [hd] using hi⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i, mem_univ _, by simp [(mem_sdiff.mp hi).2]⟩
  constructor
  · unfold errors
    simp only [hne]
    congr 1
    ext i
    simp
  · unfold excess
    rw [himg, card_image_of_injective _ q.injective, card_sdiff (subset_univ _)]
    simp only [card_univ, Fintype.card_fin]
    have hc : D.card ≤ N+1 := by simpa using card_le_univ D
    omega

theorem identity_when_left (p : Slot N → Slot N) (hp : ∀ i, p i ≤ i) :
    ∀ i, repaired p i = i := by
  intro i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h d ih =>
    let v := repaired p
    have prev (j : Slot N) (hj : j < i) : v j = j :=
      ih j.val (by rw [← hi]; exact hj) j rfl
    have hv : i ≤ v i := by
      by_cases hn : i ≤ v i
      · exact hn
      · have hh : v (v i) = v i := prev (v i) (lt_of_not_ge hn)
        have he : v i = i := v.injective hh
        exact False.elim (hn (le_of_eq he.symm))
    let j := v.symm i
    have hj : i ≤ j := by
      by_cases hn : i ≤ j
      · exact hn
      · have hh : v j = j := prev j (lt_of_not_ge hn)
        have he : v j = i := v.apply_symm_apply i
        exact False.elim (hn (le_of_eq (he.symm.trans hh)))
    have hgreedy := state_greedy p (N+1) i j i.isLt hj
    change cw (p i) (v i) ≤ cw (p i) (v j) at hgreedy
    rw [show v j = i from v.apply_symm_apply i] at hgreedy
    have hpv := le_trans (hp i) hv
    simp only [cw, if_pos (hp i), if_pos hpv] at hgreedy
    change v i = i
    apply Fin.ext
    have hpi : (p i).val ≤ i.val := hp i
    have hvi : i.val ≤ (v i).val := hv
    omega

theorem walk_threshold (j d : ℕ) (hj : 0 < j) :
    walk (fun i => if i < j then 0 else 1) d = (if d < j then 0 else 1 : ℝ) := by
  induction d with
  | zero => simp [walk, hj]
  | succ d ih =>
    rw [walk, ih]
    split_ifs <;> norm_num; omega

theorem walk_tight (m d : ℕ) (hm : 2 ≤ m)
    (hd : d < m ∨ m % 2 = 0) :
    walk (tightValue m) d = (min d (m-1) : ℕ) := by
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    have hp : d < m ∨ m % 2 = 0 := by omega
    rw [walk, ih hp]
    unfold tightValue
    by_cases h : d+1 < m
    · have h1 : d < m := by omega
      have he : d % 2 = 0 ↔ (d+1) % 2 ≠ 0 := by omega
      simp only [h, h1, true_and]
      by_cases hz : d % 2 = 0
      · have hz' : ¬ (d+1) % 2 = 0 := he.mp hz
        simp [hz, hz', Nat.min_eq_left (show d ≤ m-1 by omega),
          Nat.min_eq_left (show d+1 ≤ m-1 by omega), Nat.cast_succ]
      · have hz' : (d+1) % 2 = 0 := by omega
        simp [hz, hz', Nat.min_eq_left (show d ≤ m-1 by omega),
          Nat.min_eq_left (show d+1 ≤ m-1 by omega), Nat.cast_succ]
    · have he : m % 2 = 0 := by omega
      have hn : ¬ (d < m ∧ d % 2 = 0) := by omega
      simp [h, hn, Nat.min_eq_right (show m-1 ≤ d by omega),
        Nat.min_eq_right (show m-1 ≤ d+1 by omega)]

/-- General witness for Theorem 2.5. -/
theorem theorem_2_5_tightness (hn : 1 ≤ N) (k : ℕ) (hk : k ≤ N) :
    ∃ (v : Slot N → ℝ) (p : Slot N → Slot N),
      (∀ i, v i = 0 ∨ v i = 1) ∧ excess p = k ∧ crep v p = 1 ∧
        cost v (repaired p) = (min (4*k+1) N : ℕ) := by
  classical
  -- Step 1: define the paper’s alternating binary input and sorted reference.
  let m := min (N+1) (4*k+2)
  let j := (m+1)/2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ N+1 := min_le_left ..
  have hm4 : m ≤ 4*k+2 := min_le_right ..
  let q : Assignment N := sortedAssignment m hm hmn
  let v : Slot N → ℝ := fun i => tightValue m i.val
  let early : Finset (Slot N) := univ.filter (fun i => i.val < j ∧ i.val % 2 = 1)
  let nonzero : Finset (Slot N) := univ.erase 0
  have hesub : early ⊆ nonzero := by
    intro i hi
    have h := (mem_filter.mp hi).2
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro he
    subst i
    simp at h
  -- There are exactly floor(j/2) early ones; the paper's bound is at most k.
  have hej : j ≤ N+1 := by dsimp [j]; omega
  have heexact : early.card = j/2 := early_ones_card j hej
  have hecard : early.card ≤ k := by
    rw [heexact]
    dsimp [j]
    omega
  have hncard : k ≤ nonzero.card := by
    simpa [nonzero] using hk
  -- Step 2: extend the set of exchanged early ones to exactly k redirects.
  obtain ⟨D, hED, hDN, hD⟩ := exists_subsuperset_card_eq hesub hecard hncard
  have h0 : (0 : Slot N) ∉ D := by
    intro he
    simpa [nonzero] using hDN he
  have hq0 : q 0 = 0 := by
    apply Fin.ext
    change sortSwap m 0 = 0
    simp [sortSwap, show ¬ ((m+1)/2 ≤ 0) by omega]
  let p : Slot N → Slot N := fun i => if i ∈ D then 0 else q i
  have hcount := redirect_counts q D h0 hq0
  change errors p q = D.card ∧ excess p = D.card at hcount
  have hex : excess p = k := hcount.2.trans hD
  have herr : errors p q = excess p := hcount.1.trans hcount.2.symm
  -- Step 3: every prediction is no later than its arrival index.
  have hleft (i : Slot N) : p i ≤ i := by
    by_cases hi : i ∈ D
    · simp [p, hi]
    · simp only [p, if_neg hi]
      change sortSwap m i.val ≤ i.val
      have hn : ¬ (i.val < j ∧ i.val % 2 = 1) := by
        intro he
        exact hi (hED (mem_filter.mpr ⟨mem_univ _, he⟩))
      unfold sortSwap
      dsimp [j] at hn
      simp [hn]
      split <;> omega
  have hV : repaired p = Equiv.refl _ := by
    apply Equiv.ext
    intro i
    exact identity_when_left p hleft i
  -- Step 4: the offline repair is sorted and contains both binary values.
  have hrow : row v q = fun i => if i.val < j then 0 else 1 := by
    funext i
    exact swap_sorts m i.val hm
  have hqcost : cost v q = 1 := by
    unfold cost lengthOf
    rw [hrow]
    have hext : ∀ d ≤ N, extend (fun i : Slot N => if i.val < j then (0:ℝ) else 1) d =
        (if d < j then 0 else 1 : ℝ) := by
      intro d hd
      simp [extend, slot, Nat.min_eq_left hd]
    have hwalk : ∀ d ≤ N, walk (extend (fun i : Slot N => if i.val < j then (0:ℝ) else 1)) d =
        walk (fun i => if i < j then 0 else 1) d := by
      intro d
      induction d with
      | zero => simp [walk]
      | succ d ih =>
        intro hd
        simp only [walk]
        rw [ih (by omega), hext _ hd, hext _ (by omega)]
    rw [hwalk N le_rfl, walk_threshold j N (by dsimp [j]; omega)]
    have hjN : j ≤ N := by dsimp [j]; omega
    simp [not_lt_of_ge hjN]
  -- The sorted binary reference contains both endpoints, so OPT = 1.
  have hbinary : ∀ i, v i = 0 ∨ v i = 1 := by
    intro i
    unfold v tightValue
    split <;> simp
  have hv0 : v 0 = 0 := by
    simp [v,tightValue,show 0 < m by omega]
  have hv1 : v ⟨1,by omega⟩ = 1 := by
    simp [v,tightValue]
  have hopt : optimum v = 1 := binary_optimum v hbinary 0 ⟨1,by omega⟩ hv0 hv1
  have hmin : 1 ≤ crep v p := by
    rw [← hopt]
    exact optimum_le_crep v p
  have hmax : crep v p ≤ 1 := by
    rw [← hqcost]
    exact (cheapest_spec v p).2 q herr
  -- Step 5: arrival order has exactly m−1 transitions.
  have hvrow : row v (repaired p) = v := by rw [hV]; rfl
  have hcost : cost v (repaired p) = (min (4*k+1) N : ℕ) := by
    unfold cost lengthOf
    rw [hvrow]
    have hwalk : ∀ d ≤ N, walk (extend v) d = walk (tightValue m) d := by
      intro d
      induction d with
      | zero => simp [walk]
      | succ d ih =>
        intro hd
        simp only [walk]
        rw [ih (by omega)]
        simp [extend, slot, v, Nat.min_eq_left hd, Nat.min_eq_left (show d ≤ N by omega)]
    rw [hwalk N le_rfl, walk_tight m N hm]
    · congr 1
      dsimp [m]
      omega
    · dsimp [m]
      omega
  exact ⟨v, p, hbinary, hex, le_antisymm hmax hmin, hcost⟩

theorem section_2_exact_ratio (hn : 1 ≤ N) (k : ℕ) (hk : k ≤ N) :
    (∀ (v : Slot N → ℝ) (p : Slot N → Slot N), excess p = k → 0 < crep v p →
      cost v (repaired p) / crep v p ≤ (min (4*k+1) N : ℕ)) ∧
    (∃ (v : Slot N → ℝ) (p : Slot N → Slot N), excess p = k ∧
      0 < crep v p ∧ cost v (repaired p) / crep v p = (min (4*k+1) N : ℕ)) := by
  constructor
  · intro v p he hp
    apply (div_le_iff₀ hp).2
    have h := theorem_2_4_exact_upper v p
    rw [he] at h
    exact_mod_cast h
  · obtain ⟨v,p,_,he,hrep,hcost⟩ := theorem_2_5_tightness hn k hk
    exact ⟨v,p,he,by rw [hrep]; norm_num,by rw [hrep,div_one,hcost]⟩

end CollisionRepair
