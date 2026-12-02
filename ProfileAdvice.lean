import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Equiv.Basic

namespace ProfileAdvice

/-- Probability of obeying a proposed binary decision when the other decision
    can be better by at most `loss` and the allowed regret is `r`. -/
noncomputable def trust (r loss : ℝ) : ℝ := if loss ≤ r then 1 else r / loss

/-- An upper bound for a single price, summary, and hint. The loss is the
maximum regret from following the hint and the gain is the maximum regret
from ignoring it. Both endpoints come from the same observation. -/
theorem trust_bounds (w s loss gain : ℝ)
    (hw : 0 ≤ w) (hs : 1/2 ≤ s)
    (hl : 0 ≤ loss) (hg : 0 ≤ gain) (hf : loss + gain ≤ w) :
    let r := w*s^2
    let c := w*(1-s)^2
    let a := trust r loss
    0 ≤ a ∧ a ≤ 1 ∧ a * loss ≤ r ∧ (1-a)*gain ≤ c ∧ c ≤ r := by
  dsimp only
  have hr : 0 ≤ w*s^2 := mul_nonneg hw (sq_nonneg _)
  have hc : 0 ≤ w*(1-s)^2 := mul_nonneg hw (sq_nonneg _)
  have hcr : w*(1-s)^2 ≤ w*s^2 := by
    apply mul_le_mul_of_nonneg_left _ hw
    nlinarith
  unfold trust
  split_ifs with h
  · simpa using And.intro h (And.intro hc hcr)
  · have hpos : 0 < loss := lt_of_le_of_lt hr (lt_of_not_ge h)
    refine ⟨div_nonneg hr hl, (div_le_one hpos).mpr (le_of_lt (lt_of_not_ge h)),
      (div_mul_cancel₀ _ (ne_of_gt hpos)).le, ?_, hcr⟩
    have hcauchy : loss*gain ≤ w*((1-s)^2*loss + s^2*gain) := calc
      loss*gain ≤ (loss+gain)*((1-s)^2*loss + s^2*gain) := by
        nlinarith [sq_nonneg ((1-s)*loss-s*gain)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hf
        (add_nonneg (mul_nonneg (sq_nonneg _) hl) (mul_nonneg (sq_nonneg _) hg))
    field_simp [ne_of_gt hpos]
    nlinarith

/-- A common hint is correct in the high world and arbitrary in the low one.
At a suitable revealed price the upper guarantee is forced with equality. -/
theorem trust_lower (w s a : ℝ) (hw : 0 < w) (hs : 0 < s) (hs' : s ≤ 1)
    (hrobust : a*(w*s) ≤ w*s^2) :
    w*(1-s)^2 ≤ (1-a)*(w*(1-s)) := by
  have h : a ≤ s := (le_of_mul_le_mul_right (by nlinarith : a*(w*s) ≤ s*(w*s))
    (mul_pos hw hs))
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hw.le (sub_nonneg.mpr hs'))]

theorem minimum_robustness (w a : ℝ) (hw : 0 ≤ w) :
    w/4 ≤ max (a*(w/2)) ((1-a)*(w/2)) := by
  rcases le_total a (1/2) with h | h
  · apply le_max_of_le_right
    nlinarith [mul_nonneg hw (sub_nonneg.mpr h)]
  · apply le_max_of_le_left
    nlinarith [mul_nonneg hw (sub_nonneg.mpr h)]

/-- Maximum ambiguity in failure probability, allowing error e in every local
failure rate between the two worlds. The hypothesis q ≤ b*(p+e) follows
from the union bound on the b scopes of a cover. -/
theorem cover_width (b p q e : ℝ) (hb : 1 ≤ b) (hq : q ≤ 1)
    (hcover : q ≤ b*(p+e)) : q-p ≤ 1-1/b+e := by
  have bp : 0 < b := by linarith
  have hmul := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hb)
  field_simp [ne_of_gt bp]
  nlinarith

/-- Local observations of a synchronized failure and a uniformly located
single failure agree after a permutation of random seeds. A scope sees at
most one sentinel, represented by 'i'. -/
theorem scope_coupling {α : Type*} [DecidableEq α] (anchor i seed : α)
    (scope : Set α) (hscope : scope ⊆ {i}) :
    ∀ j ∈ scope, (seed = anchor ↔ Equiv.swap anchor i seed = j) := by
  intro j hj
  have : j = i := hscope hj
  subst j
  simp [Equiv.swap_apply_eq_iff]

/-- The window-event version of the union bound. The world under Q fails only
    when at least one monitored scope reports a failure. The reported failure
    frequencies under Q differ by at most e from those under P, and a local
    failure entails a global failure with probability p under P. -/
theorem observed_cover_width {Scope Trace : Type*} [Fintype Scope] [Fintype Trace]
    (weight : Trace → ℝ) (bad : Trace → ℝ) (localBad : Scope → Trace → ℝ)
    (p e : ℝ) (hw : ∀ x, 0 ≤ weight x)
    (cover : ∀ x, bad x ≤ ∑ j, localBad j x)
    (freq : ∀ j, ∑ x, weight x * localBad j x ≤ p + e)
    (qle : ∑ x, weight x * bad x ≤ 1) (hb : 1 ≤ Fintype.card Scope) :
    (∑ x, weight x * bad x) - p ≤ 1 - 1/(Fintype.card Scope : ℝ) + e := by
  apply cover_width _ _ _ _ (by exact_mod_cast hb) qle
  calc
    ∑ x, weight x * bad x ≤ ∑ x, weight x * ∑ j, localBad j x :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (cover x) (hw x))
    _ = ∑ j, ∑ x, weight x * localBad j x := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _j : Scope, (p+e) := Finset.sum_le_sum (fun j _ => freq j)
    _ = _ := by simp

/-- If randomization is forbidden, obey the hint exactly when its maximum
    possible loss is affordable. -/
theorem deterministic_policy (w loss gain r : ℝ) (hr : w/2 ≤ r)
    (hr' : r ≤ w) (hr0 : 0 ≤ r) (hf : loss+gain ≤ w) :
    let a : ℝ := if loss ≤ r then 1 else 0
    a*loss ≤ r ∧ (1-a)*gain ≤ w-r ∧ w-r ≤ r := by
  dsimp only
  split_ifs with h <;> constructor
  · simpa using h
  · constructor <;> linarith
  · simpa
  · constructor <;> linarith

/-- Equality in the cover bound gives one P-trace hitting every cover set.
    Matching marginal supports reproduce each of its observed patterns in a
    Q-trace, and equality also forbids two active cover sets on every such
    Q-trace. These facts produce a packing certificate. -/
theorem packing_from_local_support {Site Scope Part : Type*}
    (scopes : Scope → Set Site) (cover : Part → Scope) (tr : Set Site)
    (possible : Set (Set Site))
    (hit : ∀ i, ∃ v, v ∈ tr ∧ v ∈ scopes (cover i))
    (localMatch : ∀ j, ∃ u ∈ possible, ∀ v ∈ scopes j, (v ∈ tr ↔ v ∈ u))
    (exclusive : ∀ u ∈ possible, ∀ i k, ∀ v ∈ u, ∀ w ∈ u,
      v ∈ scopes (cover i) → w ∈ scopes (cover k) → i = k) :
    ∃ repr : Part → Site, Function.Injective repr ∧
      ∀ j i k, repr i ∈ scopes j → repr k ∈ scopes j → i = k := by
  choose repr htr hcover using hit
  have separate (j i k) (hi : repr i ∈ scopes j) (hk : repr k ∈ scopes j) : i = k := by
    obtain ⟨u, hu, agree⟩ := localMatch j
    exact exclusive u hu i k _ ((agree _ hi).mp (htr i)) _ ((agree _ hk).mp (htr k))
      (hcover i) (hcover k)
  refine ⟨repr, ?_, separate⟩
  intro i k heq
  exact separate (cover i) i k (hcover i) (heq ▸ hcover i)

/-- If every vertex has some failed color, lack of a proper coloring forces
    at least one forbidden pair to fail on this same input. -/
theorem conflict_of_all_hit {Vertex Color : Type*} (edge : Vertex → Vertex → Prop)
    (fails : Vertex → Color → Prop) (hit : ∀ v, ∃ c, fails v c)
    (uncolorable : ∀ a : Vertex → Color, ∃ u v, edge u v ∧ a u = a v) :
    ∃ u v c, edge u v ∧ fails u c ∧ fails v c := by
  choose a ha using hit
  obtain ⟨u, v, huv, same⟩ := uncolorable a
  exact ⟨u, v, a u, huv, ha u, same ▸ ha v⟩

/-- Scalar final step of the inverse-polynomial promise gap. B is excess
    activity under the high failure law and D is uncovered activity under
    the low failure law. -/
theorem strict_gap (b m p q B D : ℝ) (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hq : q ≤ 1) (hcover : q ≤ b*p)
    (defects : B+D = b*p-q)
    (conflict : p ≤ D + m*B) :
    q-p ≤ 1-1/b - 1/(b*(b*m+1)) := by
  let δ := 1-1/b-(q-p)
  have bp : 0 < b := by linarith
  have hdiv : b*(1/b)=1 := by field_simp
  have hbudget : B+D ≤ b*δ := by
    dsimp [δ]
    nlinarith [mul_nonneg (show 0 ≤ b-1 by linarith) (sub_nonneg.mpr hq)]
  have hd : 0 ≤ δ := by
    apply nonneg_of_mul_nonneg_right _ bp
    linarith
  have hm0 : 0 ≤ m := by linarith
  have hup : p ≤ b*m*δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hD, mul_le_mul_of_nonneg_left hbudget hm0]
  have hlo : 1/b ≤ p+δ := by
    apply le_of_mul_le_mul_left (a := b-1) _ (by linarith)
    have hidentity : q-p = 1-1/b-δ := by dsimp [δ]; ring
    nlinarith [mul_nonneg (show 0 ≤ b-2 by linarith) hd]
  have hunit : 1/b ≤ (b*m+1)*δ := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hunit bp.le
  have factor : 0 < b*(b*m+1) := by positivity
  have hrad : 1/(b*(b*m+1)) ≤ δ := by
    apply (div_le_iff₀ factor).mpr
    nlinarith
  dsimp [δ] at hrad
  linarith

/-- Model an exactly-one representative in each fixed clause part. A witness
    can be selected precisely when the assignment makes some literal true. -/
theorem witnesses_iff {Clause Assignment : Type*} (Lit : Clause → Type*)
    (trueLit : (j : Clause) → Lit j → Assignment → Prop) (a : Assignment) :
    (∃ chose : (j : Clause) → Lit j, ∀ j, trueLit j (chose j) a) ↔
      ∀ j, ∃ lit, trueLit j lit a := by
  constructor
  · intro ⟨pick, h⟩ j
    exact ⟨_, h j⟩
  · intro h
    choose lit hlit using h
    exact ⟨lit, hlit⟩

/-- All mandatory implications are in force. Each optional pair forces its
    clause enable bit on. Satisfying them is equivalent to satisfying exactly
    the requested subformula. -/
theorem enable_encoding {Clause Assignment : Type*} (sat : Assignment → Clause → Prop)
    (selected : Set Clause) :
    (∃ (a : Assignment) (enabled : Clause → Prop), (∀ j, j ∈ selected → enabled j) ∧ (∀ j, enabled j → sat a j)) ↔
      ∃ a, ∀ j ∈ selected, sat a j := by
  constructor
  · intro ⟨a, en, hon, implication⟩
    exact ⟨a, fun j hj => implication j (hon j hj)⟩
  · intro ⟨a, h⟩
    exact ⟨a, (· ∈ selected), fun _ hj => hj, h⟩

/-- One step splitting a long disjunction. The private auxiliary variable
    preserves the satisfying assignments on all the original variables. -/
theorem split_clause (a b rest : Prop) :
    (a ∨ b ∨ rest) ↔ ∃ z : Bool, (a ∨ b ∨ z = true) ∧ (z = false ∨ rest) := by
  constructor
  · rintro (ha | hb | hr)
    · exact ⟨false, Or.inl ha, Or.inl rfl⟩
    · exact ⟨false, Or.inr (Or.inl hb), Or.inl rfl⟩
    · exact ⟨true, Or.inr (Or.inr rfl), Or.inr hr⟩
  · rintro ⟨z, h₁, h₂⟩
    cases z <;> simp_all
    rcases h₁ with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)

end ProfileAdvice
