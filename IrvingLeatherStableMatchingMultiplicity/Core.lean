module

public import IrvingLeatherStableMatchingMultiplicity.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

namespace StableMarriage

end StableMarriage

namespace IrvingLeather

end IrvingLeather

namespace Stage3Shunt

open StableMarriage

theorem two_pow_pos (k : ℕ) : 0 < 2 ^ k := by
  positivity

def baseFin (k : ℕ) : Fin (2 ^ k) :=
  ⟨0, two_pow_pos k⟩

theorem dyadicXor_lt (k x y : ℕ) : dyadicXor k x y < 2 ^ k := by
  induction k generalizing x y with
  | zero => simp [dyadicXor]
  | succ k ih =>
      have h := ih (x / 2) (y / 2)
      rw [dyadicXor, Nat.pow_succ]
      omega

theorem dyadicXor_invol (k x y : ℕ) (hy : y < 2 ^ k) :
    dyadicXor k x (dyadicXor k x y) = y := by
  induction k generalizing x y with
  | zero =>
      change y < 1 at hy
      change 0 = y
      omega
  | succ k ih =>
      rw [Nat.pow_succ] at hy
      have hy2 : y / 2 < 2 ^ k := by omega
      rw [dyadicXor, dyadicXor]
      have hdiv : (((x + y) % 2) + 2 * dyadicXor k (x / 2) (y / 2)) / 2 =
          dyadicXor k (x / 2) (y / 2) := by omega
      rw [hdiv, ih (x / 2) (y / 2) hy2]
      omega

def dyadicXorPerm (k x : ℕ) : Equiv.Perm (Fin (2 ^ k)) where
  toFun := fun y => ⟨dyadicXor k x y.val, dyadicXor_lt k x y.val⟩
  invFun := fun y => ⟨dyadicXor k x y.val, dyadicXor_lt k x y.val⟩
  left_inv := fun y => Fin.ext (dyadicXor_invol k x y.val y.isLt)
  right_inv := fun y => Fin.ext (dyadicXor_invol k x y.val y.isLt)

def canonicalIL (k : ℕ) : Profile (2 ^ k) where
  manRank := fun m => dyadicXorPerm k m.val
  womanRank := fun w => dyadicXorPerm k (2 ^ k - 1 - w.val)

def rowTrans {k : ℕ} (p : Profile (2 ^ k)) (m : Fin (2 ^ k)) :
    Equiv.Perm (Fin (2 ^ k)) :=
  (p.manRank (baseFin k)).trans (p.manRank m).symm

noncomputable def A {k : ℕ} (p : Profile (2 ^ k)) : Anchor k where
  oppDef :=
    ((Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))).filter
      (fun mw =>
        (p.manRank mw.1 mw.2).val + (p.womanRank mw.2 mw.1).val + 1 ≠ 2 ^ k)).card
  cayleyDef :=
    ((Finset.univ : Finset ((Fin (2 ^ k) × Fin (2 ^ k)) × Fin (2 ^ k))).filter
      (fun x => x.1.1 ≠ x.1.2 ∧ p.manRank x.1.1 x.2 = p.manRank x.1.2 x.2)).card +
    ((Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))).filter
      (fun mw => rowTrans p mw.1 (rowTrans p mw.1 mw.2) ≠ mw.2)).card +
    ((Finset.univ : Finset ((Fin (2 ^ k) × Fin (2 ^ k)) × Fin (2 ^ k))).filter
      (fun x =>
        rowTrans p x.1.1 (rowTrans p x.1.2 x.2) ≠
          rowTrans p x.1.2 (rowTrans p x.1.1 x.2))).card
  flagCounts := fun r => (flagBlocks p r.val).card

noncomputable def H {k : ℕ} (p : Profile (2 ^ k)) : ℕ :=
  defectOfAnchor (A p)

noncomputable def J {k : ℕ} (p : Profile (2 ^ k)) : Profile (2 ^ k) :=
  if H p = 0 then p else canonicalIL k

lemma finSum_le (m c : ℕ) (f : Fin m → ℕ)
    (h : ∀ i, f i ≤ c) : finSum m f ≤ m * c := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
      rw [finSum, Nat.succ_mul]
      exact Nat.add_le_add (ih _ (fun i => h _)) (h _)

lemma block_lower {k : ℕ} (p : Profile (2 ^ k))
    (r : ℕ) (hr : r ≤ k) :
    2 ^ (k - r) ≤ (flagBlocks p r).card := by
  let m := baseFin k
  have he : 2 ^ (k - r) * 2 ^ r = (2 : ℕ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  let t : Fin (2 ^ (k - r)) → Fin (2 ^ k) :=
    fun i => ⟨i.val * 2 ^ r, by
      rw [← he]
      exact Nat.mul_lt_mul_of_pos_right i.isLt (two_pow_pos r)⟩
  let w : Fin (2 ^ (k - r)) → Fin (2 ^ k) :=
    fun i => (p.manRank m).symm (t i)
  have hw (i : Fin (2 ^ (k - r))) :
      (p.manRank m (w i)).val / 2 ^ r = i.val := by
    simp only [w, Equiv.apply_symm_apply, t]
    exact Nat.mul_div_cancel _ (two_pow_pos r)
  let f := fun i : Fin (2 ^ (k - r)) => dyadicBlock p r m (w i)
  have hf : Function.Injective f := by
    intro i j hij
    have hi : w i ∈ f i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [hij] at hi
    have heq := (Finset.mem_filter.mp hi).2
    change (p.manRank m (w i)).val / 2 ^ r =
      (p.manRank m (w j)).val / 2 ^ r at heq
    rw [hw, hw] at heq
    exact Fin.ext heq
  have hs : Finset.univ.image f ⊆ flagBlocks p r := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨(m, w i), Finset.mem_univ _, rfl⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ,
    Fintype.card_fin] at hc
  exact hc

lemma anchor_defect_poly_bound (k : ℕ) (p : Profile (2 ^ k)) :
    (∀ r : Fin (k + 1), 2 ^ (k - r.val) ≤ (A p).flagCounts r) ∧
      H p ≤ 4 * (2 ^ k) ^ 3 + (k + 1) * (2 ^ k) ^ 2 := by
  constructor
  · intro r
    exact block_lower p r.val (Nat.le_of_lt_succ r.isLt)
  · have hf (r : Fin (k + 1)) :
        (A p).flagCounts r - 2 ^ (k - r.val) ≤ (2 ^ k) ^ 2 := by
      apply Nat.le_trans (Nat.sub_le _ _)
      change (flagBlocks p r.val).card ≤ _
      unfold flagBlocks
      apply Nat.le_trans Finset.card_image_le
      simp [pow_two]
    have hs := finSum_le (k + 1) ((2 ^ k) ^ 2)
      (fun r => (A p).flagCounts r - 2 ^ (k - r.val)) hf
    unfold H defectOfAnchor
    apply Nat.add_le_add _ hs
    change (A p).oppDef + (A p).cayleyDef ≤ _
    unfold A
    refine Nat.le_trans
      (Nat.add_le_add (Finset.card_le_univ _)
        (Nat.add_le_add
          (Nat.add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _))
          (Finset.card_le_univ _))) ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hn := Nat.mul_le_mul_left ((2 ^ k) * (2 ^ k)) (two_pow_pos k)
    nlinarith

lemma dx_comm (k x y : ℕ) :
    dyadicXor k x y = dyadicXor k y x := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
      rw [dyadicXor, dyadicXor, ih (x / 2) (y / 2), Nat.add_comm x y]

lemma dx_zero (k y : ℕ) (hy : y < 2 ^ k) :
    dyadicXor k 0 y = y := by
  induction k generalizing y with
  | zero =>
      change y < 1 at hy
      change 0 = y
      omega
  | succ k ih =>
      rw [pow_succ] at hy
      simp only [dyadicXor, Nat.zero_add, Nat.zero_div]
      rw [ih (y / 2) (by omega)]
      omega

lemma dx_opp (k x y : ℕ) (hx : x < 2 ^ k) :
    dyadicXor k x y + dyadicXor k (2 ^ k - 1 - x) y + 1 = 2 ^ k := by
  induction k generalizing x y with
  | zero => simp [dyadicXor]
  | succ k ih =>
      rw [pow_succ] at hx ⊢
      have h := ih (x / 2) (y / 2) (by omega)
      have hd : (2 ^ k * 2 - 1 - x) / 2 = 2 ^ k - 1 - x / 2 := by omega
      simp only [dyadicXor, hd]
      omega

lemma dx_interchange (k x y z : ℕ) :
    dyadicXor k x (dyadicXor k y z) =
      dyadicXor k y (dyadicXor k x z) := by
  induction k generalizing x y z with
  | zero => rfl
  | succ k ih =>
      have hd (a b : ℕ) :
          ((a + b) % 2 + 2 * dyadicXor k (a / 2) (b / 2)) / 2 =
            dyadicXor k (a / 2) (b / 2) := by omega
      simp only [dyadicXor, hd]
      rw [ih (x / 2) (y / 2) (z / 2)]
      omega

lemma dx_quot (r k x y z : ℕ) (hr : r ≤ k)
    (hy : y < 2 ^ k) (hz : z < 2 ^ k) :
    dyadicXor k x y / 2 ^ r = dyadicXor k x z / 2 ^ r ↔
      y / 2 ^ r = z / 2 ^ r := by
  induction r generalizing k x y z with
  | zero =>
      simp only [pow_zero, Nat.div_one]
      constructor
      · intro h
        have e := congrArg (dyadicXor k x) h
        rwa [dyadicXor_invol k x y hy, dyadicXor_invol k x z hz] at e
      · exact congrArg _
  | succ r ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [pow_succ] at hy hz
          have hd (a : ℕ) : a / 2 ^ (r + 1) = a / 2 / 2 ^ r := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have he (a b : ℕ) :
              dyadicXor (k + 1) a b / 2 = dyadicXor k (a / 2) (b / 2) := by
            rw [dyadicXor]
            omega
          rw [hd, hd (dyadicXor _ _ z), hd y, hd z, he, he]
          exact ih k (x / 2) (y / 2) (z / 2) (by omega) (by omega) (by omega)

lemma canonical_flag_upper (k r : ℕ) (hr : r ≤ k) :
    (flagBlocks (canonicalIL k) r).card ≤ 2 ^ (k - r) := by
  let B := fun i : ℕ =>
    (Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun w => w.val / 2 ^ r = i)
  have hsub : flagBlocks (canonicalIL k) r ⊆
      (Finset.range (2 ^ (k - r))).image B := by
    intro b hb
    obtain ⟨⟨m, w⟩, _, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨w.val / 2 ^ r, Finset.mem_range.mpr ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (two_pow_pos r), ← pow_add,
        Nat.sub_add_cancel hr]
      exact w.isLt
    · ext z
      simp only [B, dyadicBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (dx_quot r k m.val z.val w.val hr z.isLt w.isLt).symm
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_range]))

lemma empty_count {α : Type} [Fintype α] (P : α → Prop)
    [DecidablePred P] (h : ∀ x, ¬ P x) :
    ((Finset.univ : Finset α).filter P).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext x
  simp [h x]

lemma canonical_contact (k : ℕ) : H (canonicalIL k) = 0 := by
  let p := canonicalIL k
  have tr (m w : Fin (2 ^ k)) :
      (rowTrans p m w).val = dyadicXor k m.val w.val := by
    change dyadicXor k m.val (dyadicXor k 0 w.val) = _
    rw [dx_zero k w.val w.isLt]
  have ho : (A p).oppDef = 0 := by
    unfold A
    apply empty_count
    rintro ⟨m, w⟩ h
    apply h
    change dyadicXor k m.val w.val +
      dyadicXor k (2 ^ k - 1 - w.val) m.val + 1 = _
    rw [dx_comm k m.val w.val]
    exact dx_opp k w.val m.val w.isLt
  have hc : (A p).cayleyDef = 0 := by
    dsimp only [A]
    rw [Nat.add_eq_zero, Nat.add_eq_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply empty_count
      rintro ⟨⟨m, n⟩, w⟩ ⟨hne, he⟩
      apply hne
      apply Fin.ext
      have hv := congrArg Fin.val he
      change dyadicXor k m.val w.val = dyadicXor k n.val w.val at hv
      rw [dx_comm k m.val w.val, dx_comm k n.val w.val] at hv
      have h := congrArg (dyadicXor k w.val) hv
      rwa [dyadicXor_invol k w.val m.val m.isLt,
        dyadicXor_invol k w.val n.val n.isLt] at h
    · apply empty_count
      rintro ⟨m, w⟩ h
      apply h
      apply Fin.ext
      rw [tr, tr, dyadicXor_invol k m.val w.val w.isLt]
    · apply empty_count
      rintro ⟨⟨m, n⟩, w⟩ h
      apply h
      apply Fin.ext
      simp only [tr]
      exact dx_interchange k m.val n.val w.val
  have hf (r : Fin (k + 1)) :
      (A p).flagCounts r - 2 ^ (k - r.val) ≤ 0 :=
    Nat.le_of_eq (Nat.sub_eq_zero_of_le
      (canonical_flag_upper k r.val (Nat.le_of_lt_succ r.isLt)))
  have hs := finSum_le (k + 1) 0
    (fun r => (A p).flagCounts r - 2 ^ (k - r.val)) hf
  change defectOfAnchor (A p) = 0
  unfold defectOfAnchor
  rw [ho, hc]
  omega

lemma contact_shunt_zero (k : ℕ) (p : Profile (2 ^ k)) :
    H (J p) = 0 := by
  unfold J
  split
  · assumption
  · exact canonical_contact k

lemma rank_opposition (k : ℕ) (m w : Fin (2 ^ k)) :
    ((canonicalIL k).manRank m w).val +
      ((canonicalIL k).womanRank w m).val + 1 = 2 ^ k := by
  change dyadicXor k m.val w.val +
    dyadicXor k (2 ^ k - 1 - w.val) m.val + 1 = 2 ^ k
  rw [dx_comm k m.val w.val]
  exact dx_opp k w.val m.val w.isLt

lemma stable_translation (k : ℕ) (a : Fin (2 ^ k)) :
    IsStable (canonicalIL k) (dyadicXorPerm k a.val) := by
  let μ := dyadicXorPerm k a.val
  let p := canonicalIL k
  have hm (m : Fin (2 ^ k)) : (p.manRank m (μ m)).val = a.val := by
    change dyadicXor k m.val (dyadicXor k a.val m.val) = a.val
    rw [dx_comm k a.val m.val, dyadicXor_invol k m.val a.val a.isLt]
  have hw (w : Fin (2 ^ k)) : (p.manRank (μ.symm w) w).val = a.val := by
    have h := hm (μ.symm w)
    rwa [Equiv.apply_symm_apply] at h
  intro m w h
  change IsBlockingPair p μ m w at h
  obtain ⟨_, h₁, h₂⟩ := h
  have e₁ := rank_opposition k m w
  have e₂ := rank_opposition k (μ.symm w) w
  change (p.manRank m w).val + (p.womanRank w m).val + 1 = _ at e₁
  change (p.manRank (μ.symm w) w).val +
    (p.womanRank w (μ.symm w)).val + 1 = _ at e₂
  change (p.manRank m w).val < (p.manRank m (μ m)).val at h₁
  change (p.womanRank w m).val < (p.womanRank w (μ.symm w)).val at h₂
  rw [hm] at h₁
  rw [hw] at e₂
  omega

lemma canonical_mass_lower (k : ℕ) :
    2 ^ k ≤ numStableMatchings (canonicalIL k) := by
  classical
  let f : Fin (2 ^ k) →
      {μ : Matching (2 ^ k) // IsStable (canonicalIL k) μ} :=
    fun a => ⟨dyadicXorPerm k a.val, stable_translation k a⟩
  have hf : Function.Injective f := by
    intro a b h
    have he := congrArg (fun μ : Matching (2 ^ k) => (μ (baseFin k)).val)
      (congrArg Subtype.val h)
    change dyadicXor k a.val 0 = dyadicXor k b.val 0 at he
    rw [dx_comm k a.val 0, dx_comm k b.val 0,
      dx_zero k a.val a.isLt, dx_zero k b.val b.isLt] at he
    exact Fin.ext he
  unfold numStableMatchings
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

end Stage3Shunt

namespace IrvingLeather

open StableMarriage

theorem maxStableMatchings_le_factorial (n : ℕ) :
    maxStableMatchings n ≤ Nat.factorial n := by
  classical
  unfold maxStableMatchings
  apply Finset.sup_le
  intro p _
  unfold numStableMatchings
  have h := Fintype.card_le_of_injective
    (fun μ : {μ : Matching n // IsStable p μ} => μ.val)
    Subtype.val_injective
  simpa only [Matching, Fintype.card_perm, Fintype.card_fin] using h

theorem pow_two_mass_lower (k : ℕ) :
    2 ^ k ≤ maxStableMatchings (2 ^ k) := by
  apply Nat.le_trans (Stage3Shunt.canonical_mass_lower k)
  unfold maxStableMatchings
  exact Finset.le_sup
    (f := fun p : Profile (2 ^ k) => numStableMatchings p)
    (Finset.mem_univ (Stage3Shunt.canonicalIL k))

theorem irving_leather_pow_two_lower_small (k : ℕ) (hk : k ≤ 1) :
    maxStableMatchings (2 ^ k) = irvingLeatherCount k := by
  have hlo := pow_two_mass_lower k
  have hhi := maxStableMatchings_le_factorial (2 ^ k)
  interval_cases k <;> norm_num [irvingLeatherCount, Nat.factorial] at * <;> omega

end IrvingLeather
