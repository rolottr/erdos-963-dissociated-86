module

public import Mathlib

/-! Conditional reduction to the strict positive-set bound for part ii. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace Campaign963

def RealBound : Prop :=
  ∀ A : Finset ℝ, ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ)

def PositiveBound : Prop :=
  ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) →
    ∃ B ⊆ P, P.card < 2 ^ B.card ∧ AddDissociated (B : Set ℝ)

def Select (d : ℕ) : Prop :=
  ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) → 2 ^ d ≤ P.card →
    ∃ B ⊆ P, d + 1 ≤ B.card ∧ AddDissociated (B : Set ℝ)

theorem pos_iff_select : PositiveBound ↔ ∀ d, Select d := by
  constructor
  · intro h d P hp hs
    obtain ⟨B,hB,hc,hd⟩ := h P hp
    exact ⟨B,hB,lt_of_not_ge fun he => hc.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hs),hd⟩
  · intro h P hp
    by_cases hz : P.card = 0
    · exact ⟨∅, empty_subset _, by simp [hz], by simp⟩
    obtain ⟨B,hB,hc,hd⟩ := h _ P hp (Nat.pow_log_le_self 2 hz)
    exact ⟨B,hB,Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hz |>.mp hc,hd⟩

private theorem signedChoice (A : Finset ℝ) :
    ∃ P : Finset ℝ, (∀ x ∈ P, 0 < x) ∧ A.card ≤ 2 * P.card + 1 ∧
      (P ⊆ A ∨ -P ⊆ A) := by
  let U := A.filter (0 < ·)
  let V := A.filter (· < 0)
  have hc : A.card ≤ U.card + V.card + 1 := by
    have hu : A ⊆ insert 0 (U ∪ V) := by
      intro x hx
      simp only [U,V,mem_insert,mem_union,mem_filter,hx,true_and]
      rcases lt_trichotomy x 0 with h|h|h <;> simp [h]
    exact (card_le_card hu).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  by_cases he : V.card ≤ U.card
  · exact ⟨U, fun _ h => (mem_filter.mp h).2, by omega, .inl (filter_subset ..)⟩
  · refine ⟨-V, ?_, by rw [card_neg]; omega, .inr ?_⟩
    · intro x hx
      exact neg_lt_zero.mp (mem_filter.mp (mem_neg'.mp hx)).2
    · rw [neg_neg]
      exact filter_subset ..

theorem extract_at {d : ℕ} (h : Select d) (A : Finset ℝ) (hn : 2 ^ (d+1) ≤ A.card) :
    ∃ B ⊆ A, d + 1 ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  obtain ⟨P,hp,hc,hs⟩ := signedChoice A
  rw [pow_succ] at hn
  obtain ⟨B,hB,hb,hd⟩ := h P hp (by omega)
  rcases hs with hs|hs
  · exact ⟨B,hB.trans hs,hb,hd⟩
  · refine ⟨-B,?_,by rwa [card_neg],by simpa using hd.neg⟩
    exact fun _ hx => hs (mem_neg'.mpr (hB (mem_neg'.mp hx)))

theorem extract (h : PositiveBound) : RealBound := by
  intro A
  cases he : Nat.log 2 A.card with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ d =>
    have hn : A.card ≠ 0 := by intro hz; simp [hz] at he
    exact extract_at (pos_iff_select.mp h d) A (he ▸ Nat.pow_log_le_self 2 hn)

theorem positive_floor (h : PositiveBound) :
    ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) →
      ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  intro A ha
  obtain ⟨B,hB,hc,hd⟩ := h A ha
  refine ⟨B,hB,?_,hd⟩
  by_cases hz : A.card = 0
  · simp [hz]
  exact (Nat.log_lt_of_lt_pow hz hc).le

example (d : ℕ) : ∃ P : Finset ℝ, (∀ x ∈ P, 0 < x) ∧ 2 ^ d ≤ P.card := by
  refine ⟨(range (2^d)).image fun x : ℕ => (x : ℝ) + 1, ?_, ?_⟩
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ x _ rfl
    positivity
  · rw [card_image_of_injective _ (fun x y h => by simpa using h), card_range]

private theorem abs_transfer (B : Finset ℝ) (hd : AddDissociated (B : Set ℝ)) :
    (B.image abs).card = B.card ∧ AddDissociated (↑(B.image abs) : Set ℝ) := by
  classical
  have hi : Set.InjOn abs (B : Set ℝ) := by
    intro x hx y hy he
    rcases abs_eq_abs.mp he with he|he
    · exact he
    by_contra hne
    have hh : ({x,y} : Finset ℝ) = ∅ :=
      hd (x₁ := {x,y}) (x₂ := ∅) (coe_subset.mpr (insert_subset hx (singleton_subset_iff.mpr hy))) (by simp) (by simp [hne]; exact add_eq_zero_iff_eq_neg.mpr he)
    simp at hh
  let flip := fun (s : Finset ℝ) => B.filter fun x => if x < 0 then |x| ∉ s else |x| ∈ s
  have hs : ∀ s ⊆ B.image abs,
      ∑ x ∈ flip s, x = ∑ x ∈ s, x + ∑ x ∈ B, (if x < 0 then x else 0) := by
    intro s h
    have hh : ∑ x ∈ s, x = ∑ x ∈ B.image abs, (if x ∈ s then x else 0) := by
      rw [← sum_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun hx => ⟨h hx,hx⟩, And.right⟩
    rw [hh, sum_image hi, ← sum_add_distrib]
    unfold flip
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hn : x < 0
    · by_cases hm : |x| ∈ s <;> simp only [hn,↓reduceIte,hm] <;> simp [abs_of_neg hn]
    · simp [hn,abs_of_nonneg (le_of_not_gt hn)]
  refine ⟨card_image_of_injOn hi, ?_⟩
  intro t ht u hu he
  have hf : flip t = flip u :=
    hd (x₁ := flip t) (x₂ := flip u) (coe_subset.mpr (filter_subset _ _)) (coe_subset.mpr (filter_subset _ _))
      (by
        change ∑ x ∈ flip t, x = ∑ x ∈ flip u, x
        change ∑ x ∈ t, x = ∑ x ∈ u, x at he
        rw [hs t (coe_subset.mp ht), hs u (coe_subset.mp hu), he])
  ext y
  by_cases hy : y ∈ B.image abs
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have eq : x ∈ flip t ↔ x ∈ flip u := by rw [hf]
    by_cases hn : x < 0
    · apply not_iff_not.mp
      simpa [flip,hx,hn] using eq
    · simpa [flip,hx,hn] using eq
  · exact iff_of_false (fun h => hy (coe_subset.mp ht h)) (fun h => hy (coe_subset.mp hu h))

theorem positive_of_real (h : RealBound) : PositiveBound := by
  intro P hp
  by_cases hz : P.card = 0
  · exact ⟨∅, empty_subset _, by simp [hz], by simp⟩
  have hdis : Disjoint P (-P) := by
    rw [disjoint_left]
    intro x hx hn
    exact (not_lt_of_ge (hp x hx).le) (neg_pos.mp (hp _ (mem_neg'.mp hn)))
  have hc : (P ∪ -P).card = P.card * 2 := by rw [card_union_of_disjoint hdis,card_neg,mul_two]
  obtain ⟨B,hB,hsize,hd⟩ := h (P ∪ -P)
  obtain ⟨he,habs⟩ := abs_transfer B hd
  refine ⟨_, ?_, ?_, habs⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rcases mem_union.mp (hB hx) with ha|ha
    · rwa [abs_of_pos (hp _ ha)]
    · have ht := mem_neg'.mp ha
      rwa [abs_of_neg (neg_pos.mp (hp _ ht))]
  · rw [hc, Nat.log_mul_base (by decide) hz] at hsize
    rw [he]
    exact Nat.lt_pow_of_log_lt (by decide) hsize

theorem real_iff_positive : RealBound ↔ PositiveBound :=
  ⟨positive_of_real,extract⟩

end Campaign963
namespace Campaign963

def IndependentMod (m : ℝ) (B : Finset ℝ) : Prop :=
  ∀ U ⊆ B, ∀ V ⊆ B, ∀ j : ℤ, ∑ x ∈ U, x - ∑ x ∈ V, x = j * m → U = V

def CircleSelect (d : ℕ) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a ∧ a < m) →
    2^d ≤ A.card + 1 → ∃ B ⊆ A, d ≤ B.card ∧ IndependentMod m B

theorem adjoin_pivot {m : ℝ} {B : Finset ℝ} (hm : 0 < m) (h : IndependentMod m B) :
    AddDissociated (↑(insert m B) : Set ℝ) := by
  classical
  intro U hu V hv he
  change ∑ x ∈ U, x = ∑ x ∈ V, x at he
  have split (S : Finset ℝ) :
      ∑ x ∈ S, x = ∑ x ∈ S.erase m, x + if m ∈ S then m else 0 := by
    by_cases hs : m ∈ S
    · simp only [hs, ↓reduceIte, sum_erase_add _ _ hs]
    · simp [hs]
  rw [split U, split V] at he
  have hu' := subset_insert_iff.mp (coe_subset.mp hu)
  have hv' := subset_insert_iff.mp (coe_subset.mp hv)
  have eq : U.erase m = V.erase m := by
    refine h _ hu' _ hv' ((if m ∈ V then 1 else 0) - (if m ∈ U then 1 else 0)) ?_
    split_ifs at he ⊢ <;> norm_num <;> linarith
  rw [eq] at he
  ext x
  by_cases hx : x = m
  · subst x
    by_cases hU : m ∈ U <;> by_cases hV : m ∈ V <;> simp [hU,hV] at he ⊢ <;> linarith
  · simpa [hx] using (show x ∈ U.erase m ↔ x ∈ V.erase m by rw [eq])

theorem of_circle_at {d : ℕ} (h : CircleSelect d) : Select d := by
  classical
  intro P hp hn
  have hne : P.Nonempty := card_pos.mp ((pow_pos (by decide : 0 < 2) d).trans_le hn)
  let m := P.max' hne
  have hm : m ∈ P := max'_mem _ _
  have bound : ∀ a ∈ P.erase m, 0 < a ∧ a < m := by
    intro a ha
    obtain ⟨hne',ha'⟩ := mem_erase.mp ha
    exact ⟨hp _ ha', lt_of_le_of_ne (le_max' _ _ ha') hne'⟩
  obtain ⟨B,hb,hc,hi⟩ := h m (hp _ hm) _ bound (by rw [card_erase_add_one hm]; exact hn)
  have hmb : m ∉ B := fun ha => notMem_erase _ _ (hb ha)
  exact ⟨insert m B, insert_subset hm (hb.trans (erase_subset ..)),
    by rw [card_insert_of_notMem hmb]; omega, adjoin_pivot (hp _ hm) hi⟩

theorem of_circle (h : ∀ d, CircleSelect d) : RealBound :=
  extract (pos_iff_select.mpr fun d => of_circle_at (h d))

end Campaign963

namespace Campaign963

def Label (P : Finset ℝ) (g : ℝ → ℤ) : Prop :=
  (∀ x ∈ P, 0 < g x) ∧ Set.InjOn g P ∧
  ∀ s ⊆ P, ∀ t ⊆ P, ∑ x ∈ s, x = ∑ x ∈ t, x → ∑ x ∈ s, g x = ∑ x ∈ t, g x

private theorem dirichlet_labels (P : Finset ℝ) (hp : ∀ x ∈ P, 0 < x) :
    ∃ g, Label P g := by
  classical
  let T := insert 0 P
  let D := insert (1 : ℝ) (((T ×ˢ T).image fun t => t.1 - t.2).filter (0 < ·))
  have hD : D.Nonempty := ⟨1, mem_insert_self ..⟩
  let δ := D.min' hD
  have hd : 0 < δ := by
    rcases mem_insert.mp (min'_mem _ hD) with h|h
    · change δ = 1 at h
      rw [h]
      norm_num
    · exact (mem_filter.mp h).2
  have gap (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) (h : y < x) : δ ≤ x-y := by
    apply min'_le
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,sub_pos.mpr h⟩)
  let n := 2 * P.card + 2
  let e := (equivFin P).symm
  obtain ⟨j,k,hk,_,hj⟩ := Real.exists_pi_nat_abs_mul_sub_lt
    (fun i => (e i : ℝ) * (2/δ)) (show 0 < n by unfold n; omega)
  let g : ℝ → ℤ := fun x => if h : x ∈ P then j (e.symm ⟨x,h⟩) else 0
  let c : ℝ := k * (2/δ)
  have hc : 0 < c := by unfold c; positivity
  have hδ : 2 ≤ δ * c := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    calc 2 ≤ (k : ℝ) * 2 := by linarith
         _ = δ * c := by unfold c; field_simp
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by unfold n; omega)
  have hn' : 1 / (n:ℝ) < 1 := by
    rw [div_lt_iff₀ hn]
    unfold n
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) P.card]
  have err (x : ℝ) (hx : x ∈ P) : |x*c - g x| < 1 / (n:ℝ) := by
    have h := hj (e.symm ⟨x,hx⟩)
    simp only [Equiv.apply_symm_apply] at h
    simpa only [g, dite_eq_left hx, c, mul_left_comm, mul_assoc, mul_comm] using h
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    have h := mul_le_mul_of_nonneg_right
      (gap x 0 (mem_insert_of_mem hx) (mem_insert_self ..) (hp x hx)) hc.le
    have : 0 < (g x : ℝ) := by linarith [(abs_lt.mp (err x hx)).2]
    exact_mod_cast this
  · have lt (x y : ℝ) (hx : x ∈ P) (hy : y ∈ P) (h : x < y) : g x < g y := by
      have hb := mul_le_mul_of_nonneg_right
        (gap y x (mem_insert_of_mem hy) (mem_insert_of_mem hx) h) hc.le
      rw [sub_mul] at hb
      have : (g x : ℝ) < g y := by
        linarith [(abs_lt.mp (err x hx)).1,(abs_lt.mp (err y hy)).2]
      exact_mod_cast this
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun h => (lt y x hy hx h).ne he.symm)
      (le_of_not_gt fun h => (lt x y hx hy h).ne he)
  · have sums (s : Finset ℝ) (hs : s ⊆ P) :
        |(∑ x ∈ s, x)*c - ((∑ x ∈ s, g x : ℤ) : ℝ)| < 1/2 := by
      rw [sum_mul, Int.cast_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans_lt ((sum_le_sum
        (fun x hx => (err x (hs hx)).le)).trans_lt ?_)
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_lt_div_iff₀ hn (by norm_num)]
      have hs' : (s.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hs
      unfold n
      push_cast
      linarith
    intro s hs t ht he
    have h₁ := abs_lt.mp (sums s hs)
    have h₂ := abs_lt.mp (sums t ht)
    rw [he] at h₁
    have h₃ : (∑ x ∈ s, g x : ℤ) < (∑ x ∈ t, g x : ℤ) + 1 := by
      exact_mod_cast (show ((∑ x ∈ s, g x : ℤ) : ℝ) < ((∑ x ∈ t, g x : ℤ) : ℝ) + 1 by linarith)
    have h₄ : (∑ x ∈ t, g x : ℤ) < (∑ x ∈ s, g x : ℤ) + 1 := by
      exact_mod_cast (show ((∑ x ∈ t, g x : ℤ) : ℝ) < ((∑ x ∈ s, g x : ℤ) : ℝ) + 1 by linarith)
    omega

end Campaign963

namespace Campaign963

def OddSelect (d : ℕ) : Prop :=
  ∀ A : Finset ℤ, (∀ a ∈ A, 0 < a ∧ a % 2 = 1) → 2^d < A.card →
    ∃ B ⊆ A, d + 2 ≤ B.card ∧ AddDissociated (B : Set ℤ)

private theorem odd_label (P : Finset ℝ) (hp : ∀ x ∈ P, 0 < x) (hP : P.Nonempty) :
    ∃ g, Label P g ∧ ∃ x ∈ P, g x % 2 = 1 := by
  classical
  obtain ⟨x,hx⟩ := hP
  obtain ⟨f,hf⟩ := dirichlet_labels P hp
  have E : ∃ n : ℕ, ∃ g, Label P g ∧ (g x).toNat = n := ⟨_,f,hf,rfl⟩
  obtain ⟨g,hg,hmin⟩ := Nat.find_spec E
  refine ⟨g,hg,?_⟩
  by_contra! h
  let j := fun y => g y / 2
  have hh (y) (hy : y ∈ P) : 2 * j y = g y := by
    have := h y hy
    unfold j
    omega
  have hj : Label P j := by
    refine ⟨fun y hy => ?_, fun y hy z hz he => ?_, ?_⟩
    · have := hg.1 y hy
      have := hh y hy
      omega
    · exact hg.2.1 hy hz (by rw [← hh y hy, ← hh z hz, he])
    · intro s hs t ht he
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      rw [mul_sum,mul_sum]
      exact (sum_congr rfl fun y hy => hh y (hs hy)).trans
        ((hg.2.2 s hs t ht he).trans (sum_congr rfl fun y hy => (hh y (ht hy)).symm))
  have hm : Nat.find E ≤ (j x).toNat := Nat.find_min' E ⟨j,hj,rfl⟩
  have := hj.1 x hx
  have := hh x hx
  omega

private theorem lift_label {P : Finset ℝ} {g : ℝ → ℤ} (hg : Label P g)
    {B : Finset ℤ} (hb : B ⊆ P.image g) (hd : AddDissociated (B : Set ℤ)) :
    ∃ S ⊆ P, B.card ≤ S.card ∧ AddDissociated (S : Set ℝ) := by
  classical
  let S := P.filter (fun x => g x ∈ B)
  have he : S.image g = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hb hy)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have hs : S ⊆ P := filter_subset ..
  refine ⟨S,hs,by rw [← he]; exact card_image_le,?_⟩
  intro t ht u hu htu
  have ht' := (coe_subset.mp ht).trans hs
  have hu' := (coe_subset.mp hu).trans hs
  have eq : t.image g = u.image g := by
    apply hd
    · rw [← he]
      exact coe_subset.mpr (image_mono g (coe_subset.mp ht))
    · rw [← he]
      exact coe_subset.mpr (image_mono g (coe_subset.mp hu))
    · change ∑ x ∈ t.image g, x = ∑ x ∈ u.image g, x
      rw [sum_image (hg.2.1.mono (coe_subset.mpr ht')), sum_image (hg.2.1.mono (coe_subset.mpr hu'))]
      exact hg.2.2 t ht' u hu' htu
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hyx⟩ := mem_image.mp (eq ▸ mem_image_of_mem g hx : g x ∈ u.image g)
    exact hg.2.1 (hu' hy) (ht' hx) hyx ▸ hy
  · intro hx
    obtain ⟨y,hy,hyx⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem g hx : g x ∈ t.image g)
    exact hg.2.1 (ht' hy) (hu' hx) hyx ▸ hy

private theorem even_extend {P : Finset ℝ} {g : ℝ → ℤ} (hg : Label P g)
    {x : ℝ} (hx : x ∈ P) (ho : g x % 2 = 1)
    {B : Finset ℝ} (hb : B ⊆ P.filter (fun y => g y % 2 = 0))
    (hd : AddDissociated (B : Set ℝ)) : AddDissociated (↑(insert x B) : Set ℝ) := by
  classical
  have hsub := insert_subset hx (hb.trans (filter_subset ..))
  have parity (s : Finset ℝ) (hs : s ⊆ insert x B) :
      (∑ y ∈ s, g y) % 2 = if x ∈ s then 1 else 0 := by
    have ev : 2 ∣ ∑ y ∈ s.erase x, g y := dvd_sum fun y hy =>
      Int.dvd_of_emod_eq_zero (mem_filter.mp (hb (subset_insert_iff.mp hs hy))).2
    rw [Int.dvd_iff_emod_eq_zero] at ev
    by_cases h : x ∈ s
    · rw [← add_sum_erase s g h]
      simp only [h, ↓reduceIte]
      omega
    · simpa [h] using ev
  intro t ht u hu he
  have ht' := coe_subset.mp ht
  have hu' := coe_subset.mp hu
  have hp := hg.2.2 t (ht'.trans hsub) u (hu'.trans hsub) he
  have heq : x ∈ t ↔ x ∈ u := by
    have h := parity t ht'
    rw [hp,parity u hu'] at h
    split_ifs at h <;> simp_all only [not_true_eq_false, iff_true, iff_false] <;> omega
  by_cases h : x ∈ t
  · have h' := heq.mp h
    change ∑ y ∈ t, y = ∑ y ∈ u, y at he
    rw [← add_sum_erase _ _ h, ← add_sum_erase _ _ h'] at he
    have eq : t.erase x = u.erase x := hd (coe_subset.mpr (subset_insert_iff.mp ht'))
      (coe_subset.mpr (subset_insert_iff.mp hu')) (add_left_cancel he)
    exact (insert_erase h).symm.trans ((congrArg (insert x) eq).trans (insert_erase h'))
  exact hd (coe_subset.mpr ((subset_insert_iff_of_notMem h).mp ht'))
    (coe_subset.mpr ((subset_insert_iff_of_notMem (heq.not.mp h)).mp hu')) he

theorem of_odd_at {d : ℕ} (h : ∀ k < d, OddSelect k) : Select d := by
  classical
  induction d with
  | zero =>
    intro P hp hn
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by simpa using hn)
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp [(hp _ hx).ne']⟩
  | succ d ih =>
    intro P hp hn
    obtain ⟨g,hg,x,hx,ho⟩ := odd_label P hp (card_pos.mp (lt_of_lt_of_le (by positivity) hn))
    let E := P.filter fun y => g y % 2 = 0
    by_cases he : 2^d ≤ E.card
    · obtain ⟨B,hb,hc,hd⟩ := ih (fun k hk => h k (by omega)) E
        (fun y hy => hp y (mem_filter.mp hy).1) he
      have hx' : x ∉ B := fun ha => by have := (mem_filter.mp (hb ha)).2; omega
      exact ⟨insert x B,insert_subset hx (hb.trans (filter_subset ..)),
        by rw [card_insert_of_notMem hx']; omega,even_extend hg hx ho hb hd⟩
    let O := P.filter fun y => ¬ g y % 2 = 0
    have hsize : 2^d < (O.image g).card := by
      rw [card_image_of_injOn (hg.2.1.mono (coe_subset.mpr (show O ⊆ P from filter_subset ..)))]
      have ht : E.card + O.card = P.card := card_filter_add_card_filter_not ..
      rw [pow_succ] at hn
      omega
    obtain ⟨B,hb,hc,hd⟩ := h d (by omega) _ (by
      intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨hy,hne⟩ := mem_filter.mp hy
      exact ⟨hg.1 y hy,by omega⟩) hsize
    obtain ⟨S,hs,hl,hS⟩ := lift_label hg (hb.trans (image_mono g (filter_subset ..))) hd
    exact ⟨S,hs,hc.trans hl,hS⟩

theorem of_odd (h : ∀ d, OddSelect d) : RealBound :=
  extract (pos_iff_select.mpr fun _ => of_odd_at fun k _ => h k)

end Campaign963

namespace Campaign963

private theorem signed_zero {A : Finset ℤ} (h : ¬ AddDissociated (A : Set ℤ)) :
    ∃ g : ℤ → ℤ, (∀ x, g x = 0 ∨ g x = x ∨ g x = -x) ∧ (∑ x ∈ A, g x) = 0 ∧
      ∃ x ∈ A, g x ≠ 0 ∨ x = 0 := by
  classical
  obtain ⟨s,hs,t,ht,hne,he⟩ := not_addDissociated.mp h
  let g := fun x : ℤ => (if x ∈ s then x else 0) - (if x ∈ t then x else 0)
  refine ⟨g,?_,?_,?_⟩
  · intro x
    unfold g
    split_ifs <;> simp
  · unfold g
    rw [sum_sub_distrib,sum_ite_mem,sum_ite_mem,inter_eq_right.mpr (coe_subset.mp hs),
      inter_eq_right.mpr (coe_subset.mp ht),he,sub_self]
  · by_contra! hzero
    apply hne
    ext x
    by_cases hx : x ∈ A
    · obtain ⟨hz,hx0⟩ := hzero x hx
      unfold g at hz
      split_ifs at hz <;> grind
    · exact iff_of_false (fun h => hx (coe_subset.mp hs h)) (fun h => hx (coe_subset.mp ht h))

set_option maxHeartbeats 1500000 in
private theorem four_signed {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) (od : d % 2 = 1)
    (g : ℤ → ℤ) (hg : ∀ x, g x = 0 ∨ g x = x ∨ g x = -x)
    (hs : g a + g b + g c + g d = 0) (hn : g a ≠ 0 ∨ g b ≠ 0 ∨ g c ≠ 0 ∨ g d ≠ 0) :
    d = c+b+a ∨ d = c+b-a := by
  have := hg a
  have := hg b
  have := hg c
  have := hg d
  omega

set_option maxHeartbeats 1000000 in
private theorem four_clash {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) (od : d % 2 = 1)
    (h : ¬ AddDissociated (↑({a,b,c,d} : Finset ℤ) : Set ℤ)) :
    d = c+b+a ∨ d = c+b-a := by
  obtain ⟨g,hg,hs,hn⟩ := signed_zero h
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hbd := hbc.trans hcd
  simp [hab.ne,hbc.ne,hcd.ne,hac.ne,had.ne,hbd.ne] at hs
  have nz : g a ≠ 0 ∨ g b ≠ 0 ∨ g c ≠ 0 ∨ g d ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hn
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  exact four_signed ha hab hbc hcd oa ob oc od g hg (by omega) nz

private theorem three_odd {a b c : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) :
    AddDissociated (↑({a,b,c} : Finset ℤ) : Set ℤ) := by
  have h : AddDissociated (↑({a,b,c,a+b+c+2} : Finset ℤ) : Set ℤ) := by
    by_contra hno
    have := four_clash ha hab hbc (by omega) oa ob oc (by omega) hno
    omega
  apply h.subset
  simp
  grind

private theorem ordered {A : Finset ℤ} {k : ℕ} (h : k ≤ A.card) :
    ∃ f : Fin k ↪o ℤ, ∀ i, f i ∈ A := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq h
  exact ⟨S.orderEmbOfFin hc, fun i => hs (orderEmbOfFin_mem S hc i)⟩

theorem odd_zero : OddSelect 0 := by
  intro A hp hn
  obtain ⟨f,hf⟩ := ordered (A := A) (show 2 ≤ A.card by norm_num at hn; omega)
  let a := f 0
  let b := f 1
  have ha := hp a (hf 0)
  have hb := hp b (hf 1)
  have hab : a < b := f.strictMono (by decide : (0 : Fin 2) < 1)
  have h := three_odd ha.1 hab (show b < b+2 by omega) ha.2 hb.2 (by omega)
  refine ⟨{a,b},insert_subset (hf 0) (singleton_subset_iff.mpr (hf 1)),by simp [hab.ne],?_⟩
  apply h.subset
  simp
  grind

theorem odd_one : OddSelect 1 := by
  intro A hp hn
  obtain ⟨f,hf⟩ := ordered (A := A) (show 3 ≤ A.card by norm_num at hn; omega)
  have h01 := f.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 := f.strictMono (by decide : (1 : Fin 3) < 2)
  exact ⟨{f 0,f 1,f 2},insert_subset (hf 0) (insert_subset (hf 1) (singleton_subset_iff.mpr (hf 2))),
    by simp [h01.ne,h12.ne,(h01.trans h12).ne],three_odd (hp _ (hf 0)).1 h01 h12
      (hp _ (hf 0)).2 (hp _ (hf 1)).2 (hp _ (hf 2)).2⟩

theorem odd_two : OddSelect 2 := by
  intro A hp hn
  obtain ⟨f,hf⟩ := ordered (A := A) (show 5 ≤ A.card by norm_num at hn; omega)
  by_contra! hno
  have clash (i j k l : Fin 5) (a : i < j) (b : j < k) (c : k < l) :
      f l = f k + f j + f i ∨ f l = f k + f j - f i := by
    apply four_clash (hp _ (hf i)).1 (f.strictMono a) (f.strictMono b) (f.strictMono c)
      (hp _ (hf i)).2 (hp _ (hf j)).2 (hp _ (hf k)).2 (hp _ (hf l)).2
    exact hno _ (insert_subset (hf i) (insert_subset (hf j) (insert_subset (hf k)
      (singleton_subset_iff.mpr (hf l))))) (by
        simp [a.ne,b.ne,c.ne,(a.trans b).ne,(b.trans c).ne,((a.trans b).trans c).ne])
  have ha := (hp _ (hf 0)).1
  have := clash 0 1 2 3 (by decide) (by decide) (by decide)
  have := clash 0 1 2 4 (by decide) (by decide) (by decide)
  have := clash 0 1 3 4 (by decide) (by decide) (by decide)
  have := clash 0 2 3 4 (by decide) (by decide) (by decide)
  have := f.strictMono (by decide : (0 : Fin 5) < 1)
  have := f.strictMono (by decide : (1 : Fin 5) < 2)
  have := f.strictMono (by decide : (3 : Fin 5) < 4)
  omega

set_option maxHeartbeats 6000000 in
private theorem five_clash {a b c d e : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (oa : a % 2 = 1) (ob : b % 2 = 1)
    (oc : c % 2 = 1) (od : d % 2 = 1) (oe : e % 2 = 1)
    (h : ¬ AddDissociated (↑({a,b,c,d,e} : Finset ℤ) : Set ℤ)) :
    d = c + b + a ∨ d = c + b - a ∨
    e = c + b + a ∨ e = c + b - a ∨
    e = d + b + a ∨ e = d + b - a ∨
    e = d + c + a ∨ e = d + c - a ∨
    e = d + c + b ∨ e = d + c - b := by
  obtain ⟨g,hg,hs,hn⟩ := signed_zero h
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hae := had.trans hde
  have hbd := hbc.trans hcd
  have hbe := hbd.trans hde
  have hce := hcd.trans hde
  simp [hab.ne,hbc.ne,hcd.ne,hde.ne,hac.ne,had.ne,hae.ne,hbd.ne,hbe.ne,hce.ne] at hs
  have nz : g a ≠ 0 ∨ g b ≠ 0 ∨ g c ≠ 0 ∨ g d ≠ 0 ∨ g e ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hn
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
  have zero : g e = 0 ∨ g d = 0 ∨ g c = 0 ∨ g b = 0 ∨ g a = 0 := by
    have := hg a
    have := hg b
    have := hg c
    have := hg d
    have := hg e
    omega
  rcases zero with h0|h0|h0|h0|h0
  · have hh := four_signed ha hab hbc hcd oa ob oc od g hg
      (by omega) (by omega)
    rcases hh with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hh := four_signed ha hab hbc hce oa ob oc oe g hg
      (by omega) (by omega)
    right; right; rcases hh with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hh := four_signed ha hab hbd hde oa ob od oe g hg
      (by omega) (by omega)
    right; right; right; right; rcases hh with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hh := four_signed ha hac hcd hde oa oc od oe g hg
      (by omega) (by omega)
    right; right; right; right; right; right; rcases hh with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hh := four_signed (show 0 < b by omega) hbc hcd hde ob oc od oe g hg
      (by omega) (by omega)
    right; right; right; right; right; right; right; right; exact hh

private def ClashAt (f : Fin 9 ↪o ℤ) : Prop :=
  ∀ i j k l : Fin 9, i < j ∧ j < k ∧ k < l ∧ l < 8 →
    f l = f k + f j + f i ∨ f l = f k + f j - f i ∨
    f 8 = f k + f j + f i ∨ f 8 = f k + f j - f i ∨
    f 8 = f l + f j + f i ∨ f 8 = f l + f j - f i ∨
    f 8 = f l + f k + f i ∨ f 8 = f l + f k - f i ∨
    f 8 = f l + f k + f j ∨ f 8 = f l + f k - f j

private theorem clash_at {A : Finset ℤ} (hp : ∀ a ∈ A, 0 < a ∧ a % 2 = 1)
    (f : Fin 9 ↪o ℤ) (hf : ∀ i, f i ∈ A)
    (hno : ∀ B ⊆ A, 5 ≤ B.card → ¬ AddDissociated (B : Set ℤ)) : ClashAt f := by
  rintro i j k l ⟨a,b,c,d⟩
  apply five_clash (hp _ (hf i)).1 (f.strictMono a) (f.strictMono b)
    (f.strictMono c) (f.strictMono d) (hp _ (hf i)).2 (hp _ (hf j)).2
    (hp _ (hf k)).2 (hp _ (hf l)).2 (hp _ (hf 8)).2
  exact hno _ (insert_subset (hf i) (insert_subset (hf j) (insert_subset (hf k)
    (insert_subset (hf l) (singleton_subset_iff.mpr (hf 8)))))) (by
      simp [a.ne,b.ne,c.ne,d.ne,(a.trans b).ne,(b.trans c).ne,(c.trans d).ne,
        ((a.trans b).trans c).ne,((b.trans c).trans d).ne,(((a.trans b).trans c).trans d).ne])

/- Each branch chooses four of the first eight labels and the last label.
The two signs for each deleted position are the ten alternatives of five_clash.
Consecutive contradictory alternatives close by strict order and positivity.
The argument uses 112 applications of H and no external arithmetic oracle. -/
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
private theorem no_pattern (f : Fin 9 ↪o ℤ) (hp : 0 < f 0) (H : ClashAt f) : False := by
  have hlt0 := f.strictMono (by decide : (0 : Fin 9) < 1)
  have hlt1 := f.strictMono (by decide : (1 : Fin 9) < 2)
  have hlt2 := f.strictMono (by decide : (2 : Fin 9) < 3)
  have hlt3 := f.strictMono (by decide : (3 : Fin 9) < 4)
  have hlt4 := f.strictMono (by decide : (4 : Fin 9) < 5)
  have hlt5 := f.strictMono (by decide : (5 : Fin 9) < 6)
  have hlt6 := f.strictMono (by decide : (6 : Fin 9) < 7)
  have hlt7 := f.strictMono (by decide : (7 : Fin 9) < 8)
  rcases H 1 3 4 5 (by decide) with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0
  · rcases H 0 1 2 3 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    · rcases H 0 1 2 4 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    · rcases H 0 1 2 4 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      · rcases H 0 1 3 4 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3
        · omega
        · rcases H 0 2 3 4 (by decide) with h4|h4|h4|h4|h4|h4|h4|h4|h4|h4
          iterate 8 omega
          · rcases H 0 3 4 6 (by decide) with h5|h5|h5|h5|h5|h5|h5|h5|h5|h5
            iterate 4 omega
            · rcases H 0 2 3 5 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6 <;> omega
            · rcases H 0 4 6 7 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 9 omega
              · rcases H 0 5 6 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
            · rcases H 0 2 3 5 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6 <;> omega
            · rcases H 1 2 4 6 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 4 omega
              · rcases H 0 1 2 5 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
              iterate 5 omega
            · omega
            · rcases H 0 4 6 7 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 9 omega
              · rcases H 0 5 6 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
          · omega
        iterate 8 omega
      iterate 9 omega
    iterate 8 omega
  · rcases H 2 3 4 5 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    iterate 2 omega
    · rcases H 0 1 2 3 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      · rcases H 0 1 2 4 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3 <;> omega
      · rcases H 0 1 2 4 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3
        · rcases H 0 1 3 4 (by decide) with h4|h4|h4|h4|h4|h4|h4|h4|h4|h4
          · omega
          · rcases H 0 3 4 5 (by decide) with h5|h5|h5|h5|h5|h5|h5|h5|h5|h5
            iterate 4 omega
            · rcases H 0 1 2 5 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 8 omega
              · rcases H 0 3 6 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7
                · omega
                · rcases H 1 2 3 6 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8
                  · rcases H 0 1 3 6 (by decide) with h9|h9|h9|h9|h9|h9|h9|h9|h9|h9
                    iterate 4 omega
                    · rcases H 0 2 3 6 (by decide) with h10|h10|h10|h10|h10|h10|h10|h10|h10|h10 <;> omega
                    iterate 5 omega
                  iterate 9 omega
                · omega
                · rcases H 0 4 6 7 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8
                  iterate 9 omega
                  · rcases H 0 5 6 7 (by decide) with h9|h9|h9|h9|h9|h9|h9|h9|h9|h9 <;> omega
                · omega
                · rcases H 1 2 3 6 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8
                  · rcases H 1 2 3 7 (by decide) with h9|h9|h9|h9|h9|h9|h9|h9|h9|h9 <;> omega
                  iterate 9 omega
                · omega
                · rcases H 0 4 5 6 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8
                  · omega
                  · rcases H 0 4 5 7 (by decide) with h9|h9|h9|h9|h9|h9|h9|h9|h9|h9 <;> omega
                  iterate 8 omega
                · omega
                · rcases H 3 4 5 6 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8
                  · omega
                  · rcases H 3 4 5 7 (by decide) with h9|h9|h9|h9|h9|h9|h9|h9|h9|h9 <;> omega
                  iterate 8 omega
              · omega
            · rcases H 0 3 6 7 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 9 omega
              · rcases H 0 4 5 6 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
            · rcases H 0 1 2 5 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 8 omega
              · rcases H 0 1 3 5 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7
                · rcases H 0 2 3 5 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8
                  · omega
                  · rcases H 1 3 6 7 (by decide) with h9|h9|h9|h9|h9|h9|h9|h9|h9|h9
                    · omega
                    · rcases H 1 2 3 6 (by decide) with h10|h10|h10|h10|h10|h10|h10|h10|h10|h10
                      · rcases H 1 2 4 6 (by decide) with h11|h11|h11|h11|h11|h11|h11|h11|h11|h11
                        iterate 7 omega
                        · rcases H 0 4 6 7 (by decide) with h12|h12|h12|h12|h12|h12|h12|h12|h12|h12
                          iterate 9 omega
                          · rcases H 0 5 6 7 (by decide) with h13|h13|h13|h13|h13|h13|h13|h13|h13|h13 <;> omega
                        · omega
                        · rcases H 1 3 4 6 (by decide) with h12|h12|h12|h12|h12|h12|h12|h12|h12|h12 <;> omega
                      iterate 9 omega
                    · omega
                    · rcases H 0 3 6 7 (by decide) with h10|h10|h10|h10|h10|h10|h10|h10|h10|h10
                      iterate 9 omega
                      · rcases H 0 4 6 7 (by decide) with h11|h11|h11|h11|h11|h11|h11|h11|h11|h11 <;> omega
                    · omega
                    · rcases H 1 2 3 6 (by decide) with h10|h10|h10|h10|h10|h10|h10|h10|h10|h10
                      · rcases H 1 2 4 6 (by decide) with h11|h11|h11|h11|h11|h11|h11|h11|h11|h11
                        iterate 7 omega
                        · rcases H 0 4 6 7 (by decide) with h12|h12|h12|h12|h12|h12|h12|h12|h12|h12
                          iterate 9 omega
                          · rcases H 0 5 6 7 (by decide) with h13|h13|h13|h13|h13|h13|h13|h13|h13|h13 <;> omega
                        · omega
                        · rcases H 1 3 4 6 (by decide) with h12|h12|h12|h12|h12|h12|h12|h12|h12|h12 <;> omega
                      iterate 9 omega
                    · omega
                    · rcases H 1 2 3 6 (by decide) with h10|h10|h10|h10|h10|h10|h10|h10|h10|h10
                      · rcases H 1 2 3 7 (by decide) with h11|h11|h11|h11|h11|h11|h11|h11|h11|h11 <;> omega
                      iterate 9 omega
                    · omega
                    · rcases H 3 4 5 6 (by decide) with h10|h10|h10|h10|h10|h10|h10|h10|h10|h10
                      · omega
                      · rcases H 3 4 5 7 (by decide) with h11|h11|h11|h11|h11|h11|h11|h11|h11|h11 <;> omega
                      iterate 8 omega
                  iterate 8 omega
                iterate 9 omega
              · omega
            · rcases H 0 4 6 7 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 9 omega
              · rcases H 0 5 6 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
            · omega
            · rcases H 0 4 5 6 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 9 omega
              · rcases H 0 4 5 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
          iterate 8 omega
        iterate 9 omega
      iterate 8 omega
    · omega
    · rcases H 0 1 2 4 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      · rcases H 0 1 2 5 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3 <;> omega
      · rcases H 0 1 2 3 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3 <;> omega
      iterate 8 omega
    · rcases H 0 3 5 6 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      iterate 9 omega
      · rcases H 0 3 5 7 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3 <;> omega
    · rcases H 0 3 4 5 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    · rcases H 0 4 5 6 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      iterate 9 omega
      · rcases H 0 4 5 7 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3 <;> omega
    · rcases H 1 2 3 5 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      · rcases H 0 1 2 5 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3 <;> omega
      iterate 9 omega
    · rcases H 0 4 5 6 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      iterate 9 omega
      · rcases H 0 4 5 7 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3 <;> omega
  · rcases H 0 1 2 3 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    · rcases H 0 1 2 4 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    · rcases H 0 1 2 4 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2
      · rcases H 0 2 3 4 (by decide) with h3|h3|h3|h3|h3|h3|h3|h3|h3|h3
        · omega
        · rcases H 1 4 5 6 (by decide) with h4|h4|h4|h4|h4|h4|h4|h4|h4|h4
          · omega
          · rcases H 2 3 4 5 (by decide) with h5|h5|h5|h5|h5|h5|h5|h5|h5|h5
            · omega
            · rcases H 1 3 5 7 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              iterate 5 omega
              · rcases H 1 4 5 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7
                iterate 9 omega
                · rcases H 2 3 5 7 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8 <;> omega
              · omega
              · rcases H 1 3 5 6 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
              · omega
              · rcases H 3 4 5 6 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
            iterate 8 omega
          · omega
          · rcases H 0 4 5 6 (by decide) with h5|h5|h5|h5|h5|h5|h5|h5|h5|h5
            iterate 9 omega
            · rcases H 0 4 5 7 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6 <;> omega
          · omega
          · rcases H 0 4 6 7 (by decide) with h5|h5|h5|h5|h5|h5|h5|h5|h5|h5
            iterate 9 omega
            · rcases H 0 5 6 7 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6 <;> omega
          · omega
          · rcases H 2 3 4 5 (by decide) with h5|h5|h5|h5|h5|h5|h5|h5|h5|h5
            · omega
            · rcases H 2 3 4 6 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6 <;> omega
            iterate 8 omega
          · omega
          · rcases H 0 5 6 7 (by decide) with h5|h5|h5|h5|h5|h5|h5|h5|h5|h5
            iterate 9 omega
            · rcases H 1 3 5 6 (by decide) with h6|h6|h6|h6|h6|h6|h6|h6|h6|h6
              · omega
              · rcases H 1 3 5 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7
                iterate 5 omega
                · rcases H 2 3 5 6 (by decide) with h8|h8|h8|h8|h8|h8|h8|h8|h8|h8 <;> omega
                iterate 4 omega
              · omega
              · rcases H 0 3 5 6 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
              · omega
              · rcases H 0 3 6 7 (by decide) with h7|h7|h7|h7|h7|h7|h7|h7|h7|h7 <;> omega
              iterate 4 omega
        iterate 8 omega
      iterate 9 omega
    iterate 8 omega
  · rcases H 0 3 4 5 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    iterate 9 omega
    · rcases H 0 3 4 6 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases H 0 1 2 4 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    · rcases H 0 1 2 5 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    · rcases H 0 1 2 3 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    iterate 8 omega
  · rcases H 0 3 5 6 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    iterate 9 omega
    · rcases H 0 3 5 7 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases H 0 1 2 4 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    · rcases H 0 1 2 5 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    · rcases H 0 1 2 3 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    iterate 8 omega
  · rcases H 0 4 5 6 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    iterate 9 omega
    · rcases H 0 4 5 7 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases H 0 1 2 4 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    · rcases H 0 1 2 5 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    · rcases H 0 1 2 3 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega
    iterate 8 omega
  · rcases H 0 4 5 6 (by decide) with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    iterate 9 omega
    · rcases H 0 4 5 7 (by decide) with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;> omega

theorem odd_three : OddSelect 3 := by
  intro A hp hn
  obtain ⟨f,hf⟩ := ordered (A := A) (show 9 ≤ A.card by norm_num at hn; omega)
  by_contra! hno
  exact no_pattern f (hp _ (hf 0)).1 (clash_at hp f hf hno)

theorem through_63 (A : Finset ℝ) (ha : A.card < 64) :
    ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  have h : Nat.log 2 A.card < 6 :=
    Nat.log_lt_of_lt_pow' (by decide) (by norm_num; exact ha)
  cases he : Nat.log 2 A.card with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ d =>
    have hn : A.card ≠ 0 := by intro hz; simp [hz] at he
    refine extract_at (of_odd_at ?_) A (he ▸ Nat.pow_log_le_self 2 hn)
    intro k hk
    have h₃ : k ≤ 3 := by omega
    interval_cases k
    · exact odd_zero
    · exact odd_one
    · exact odd_two
    · exact odd_three

theorem through_31 (A : Finset ℝ) (ha : A.card < 32) :
    ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  exact through_63 A (by omega)

end Campaign963

namespace Campaign963

def NoPick (P : Finset ℤ) (h : ℕ) : Prop :=
  ∀ B ⊆ P, AddDissociated (B : Set ℤ) → B.card < h

def UpperSlice (h : ℕ) : Prop :=
  ∀ u : ℤ, ∀ U : Finset ℤ, (∀ x ∈ U, 0 < x ∧ x ≤ u ∧ u < (h : ℤ) * x) →
    NoPick U h → 65 * U.card ≤ 16 * 2^h

private theorem extend_max {B : Finset ℤ} {u : ℤ}
    (hp : ∀ x ∈ B, 0 < x) (hb : ∑ x ∈ B, x < u) (hd : AddDissociated (B : Set ℤ)) :
    AddDissociated (↑(insert u B) : Set ℤ) := by
  classical
  have side (s t : Finset ℤ) (hs : s ⊆ insert u B) (ht : t ⊆ insert u B)
      (he : ∑ x ∈ s, x = ∑ x ∈ t, x) (hu : u ∈ s) : u ∈ t := by
    by_contra hno
    have h₁ := subset_insert_iff.mp hs
    have h₂ := (subset_insert_iff_of_notMem hno).mp ht
    have h₃ : 0 ≤ ∑ x ∈ s.erase u, x := sum_nonneg fun x hx => (hp x (h₁ hx)).le
    have h₄ : ∑ x ∈ t, x ≤ ∑ x ∈ B, x :=
      sum_le_sum_of_subset_of_nonneg h₂ (fun x hx _ => (hp x hx).le)
    rw [← add_sum_erase _ _ hu] at he
    omega
  intro s hs t ht he
  have hs' := coe_subset.mp hs
  have ht' := coe_subset.mp ht
  change ∑ x ∈ s, x = ∑ x ∈ t, x at he
  by_cases hu : u ∈ s
  · have hv := side s t hs' ht' he hu
    rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ hv] at he
    have eq : s.erase u = t.erase u := hd (coe_subset.mpr (subset_insert_iff.mp hs'))
      (coe_subset.mpr (subset_insert_iff.mp ht')) (add_left_cancel he)
    exact (insert_erase hu).symm.trans ((congrArg (insert u) eq).trans (insert_erase hv))
  have hv : u ∉ t := fun h => hu (side t s ht' hs' he.symm h)
  exact hd (coe_subset.mpr ((subset_insert_iff_of_notMem hu).mp hs'))
    (coe_subset.mpr ((subset_insert_iff_of_notMem hv).mp ht')) he

private theorem peel {h : ℕ} {P : Finset ℤ} (hp : ∀ x ∈ P, 0 < x) (hn : NoPick P (h+1))
    {u : ℤ} (hu : u ∈ P) : NoPick (P.filter fun x => (↑(h+1 : ℕ) : ℤ) * x ≤ u) h := by
  classical
  intro B hB hd
  by_contra! hge
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq hge
  have hsp : S ⊆ P := hs.trans (hB.trans (filter_subset ..))
  have hpos := hp _ hu
  have bound : ∑ x ∈ S, x < u := by
    have h₁ : (↑(h+1 : ℕ) : ℤ) * ∑ x ∈ S, x ≤ ∑ _x ∈ S, u := by
      rw [mul_sum]
      exact sum_le_sum fun _ hx => (mem_filter.mp (hB (hs hx))).2
    rw [sum_const,nsmul_eq_mul,hc] at h₁
    push_cast at h₁
    apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ h+1 by omega)
    rw [add_mul (h : ℤ) 1 u,one_mul]
    omega
  have hspos := fun x hx => hp x (hsp hx)
  have hnot : u ∉ S := by
    intro hm
    exact bound.not_ge (single_le_sum (f := fun x : ℤ => x) (fun x hx => (hspos x hx).le) hm)
  have := hn _ (insert_subset hu hsp) (extend_max hspos bound (hd.subset (coe_subset.mpr hs)))
  rw [card_insert_of_notMem hnot,hc] at this
  omega

def Seed (H : ℕ) : Prop :=
  ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) → NoPick P H → P.card < 4 * 2^H

theorem slice_recurrence {H : ℕ} (seed : Seed H) (top : ∀ h > H, UpperSlice h)
    (h : ℕ) (hh : H ≤ h) (P : Finset ℤ) (hp : ∀ x ∈ P, 0 < x)
    (hn : NoPick P h) : 65 * P.card < 32 * 2^h + 228 * 2^H := by
  classical
  induction h, hh using Nat.le_induction generalizing P with
  | base => have := seed P hp hn; omega
  | succ h hh ih =>
    by_cases hem : P.Nonempty
    · let u := P.max' hem
      let F := fun x : ℤ => (↑(h+1 : ℕ) : ℤ) * x ≤ u
      have hu : u ∈ P := max'_mem _ _
      have hlow := ih (P.filter F) (fun x hx => hp _ (mem_filter.mp hx).1) (peel hp hn hu)
      have hhigh := top (h+1) (by omega) u (P.filter fun x => ¬ F x)
        (fun x hx => ⟨hp _ (mem_filter.mp hx).1, le_max' _ _ (mem_filter.mp hx).1,
          lt_of_not_ge (mem_filter.mp hx).2⟩)
        (fun B hb => hn B (hb.trans (filter_subset ..)))
      have ht : (P.filter F).card + (P.filter fun x => ¬ F x).card = P.card := card_filter_add_card_filter_not F
      rw [pow_succ] at hhigh ⊢
      omega
    · rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
      have : 0 < (2:ℕ)^H := by positivity
      omega

theorem select_of_slices {H d : ℕ} (seed : Seed H) (top : ∀ h > H, UpperSlice h)
    (hd : H+8 ≤ d) : Select d := by
  intro P hp hn
  obtain ⟨g,hg⟩ := dirichlet_labels P hp
  have hi : ∀ y ∈ P.image g, 0 < y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hg.1 x hx
  by_contra! hno
  have hfail : NoPick (P.image g) (d+1) := by
    intro B hB hb
    obtain ⟨S,hS,hc,hs⟩ := lift_label hg hB hb
    exact lt_of_not_ge fun h => hno S hS (h.trans hc) hs
  have hineq := slice_recurrence seed top (d+1) (by omega) _ hi hfail
  rw [card_image_of_injOn hg.2.1, pow_succ] at hineq
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [pow_add] at hpow
  norm_num at hpow
  omega

end Campaign963

namespace Campaign963

def Compatible (A : Finset ℤ) (k : ℕ) (g : ℤ → ℤ) : Prop :=
  ∀ T ⊆ A, T.card = k → ∃ U ⊆ T, ∃ V ⊆ T, U ≠ V ∧
    ∑ x ∈ U, x = ∑ x ∈ V, x ∧ (∑ x ∈ U, g x) % 2 = (∑ x ∈ V, g x) % 2

private theorem color_bound {d : ℕ} (prev : OddSelect d)
    {A : Finset ℤ} (ha : ∀ a ∈ A, 0 < a ∧ a % 2 = 1)
    {g : ℤ → ℤ} (hc : Compatible A (d+3) g) {x : ℤ} (hx : x ∈ A) (ho : g x % 2 = 1) :
    (A.filter fun y => g y % 2 = 0).card ≤ 2^d := by
  by_contra! h
  obtain ⟨B,hb,hsize,hb'⟩ := prev _ (fun y hy => ha y (mem_filter.mp hy).1) h
  obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq hsize
  have heven (y : ℤ) (hy : y ∈ S) : g y % 2 = 0 := (mem_filter.mp (hb (hs hy))).2
  have hx' : x ∉ S := fun hy => by have := heven x hy; omega
  have hd := hb'.subset (coe_subset.mpr hs)
  obtain ⟨U,hu,V,hv,hne,he,hp⟩ := hc (insert x S)
    (insert_subset hx (hs.trans (hb.trans (filter_subset ..))))
    (by rw [card_insert_of_notMem hx',hcard])
  have parity (T : Finset ℤ) (ht : T ⊆ insert x S) :
      (∑ y ∈ T, g y) % 2 = if x ∈ T then 1 else 0 := by
    have ev : 2 ∣ ∑ y ∈ T.erase x, g y := dvd_sum fun y hy =>
      Int.dvd_of_emod_eq_zero (heven y (subset_insert_iff.mp ht hy))
    rw [Int.dvd_iff_emod_eq_zero] at ev
    by_cases h : x ∈ T
    · rw [← add_sum_erase T g h]
      simp only [h, ↓reduceIte]
      omega
    · simpa [h] using ev
  rw [parity U hu,parity V hv] at hp
  by_cases hu' : x ∈ U
  · have hv' : x ∈ V := by simpa [hu'] using hp
    rw [← add_sum_erase _ _ hu', ← add_sum_erase _ _ hv'] at he
    have eq : U.erase x = V.erase x := hd (coe_subset.mpr (subset_insert_iff.mp hu))
      (coe_subset.mpr (subset_insert_iff.mp hv)) (add_left_cancel he)
    exact hne ((insert_erase hu').symm.trans ((congrArg (insert x) eq).trans (insert_erase hv')))
  have hv' : x ∉ V := by simpa [hu'] using hp
  exact hne (hd (coe_subset.mpr ((subset_insert_iff_of_notMem hu').mp hu))
    (coe_subset.mpr ((subset_insert_iff_of_notMem hv').mp hv)) he)

theorem color_rigidity {d : ℕ} (prev : OddSelect d)
    {A : Finset ℤ} (ha : ∀ a ∈ A, 0 < a ∧ a % 2 = 1) (hn : 2^(d+1) < A.card)
    {g : ℤ → ℤ} (hc : Compatible A (d+3) g) :
    ∀ x ∈ A, ∀ y ∈ A, g x % 2 = g y % 2 := by
  let f := fun z => z - g z
  have hf : Compatible A (d+3) f := by
    intro T ht hsize
    obtain ⟨U,hu,V,hv,hne,he,hp⟩ := hc T ht hsize
    refine ⟨U,hu,V,hv,hne,he,?_⟩
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib,he]
    omega
  have bad (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A) (h0 : g x % 2 = 0) (h1 : g y % 2 = 1) :
      False := by
    have hu := color_bound prev ha hc hy h1
    have hv := color_bound prev ha hf hx (by unfold f; have := (ha x hx).2; omega)
    have hsub : (A.filter fun y => ¬ g y % 2 = 0) ⊆ A.filter fun y => f y % 2 = 0 := by
      intro z hz
      obtain ⟨hz,hne⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,by unfold f; have := (ha z hz).2; omega⟩
    have := card_le_card hsub
    have ht := card_filter_add_card_filter_not (s := A) (fun y => g y % 2 = 0)
    rw [pow_succ] at hn
    omega
  intro x hx y hy
  by_contra hne
  by_cases h : g x % 2 = 0
  · exact bad x y hx hy h (by omega)
  · exact bad y x hy hx (by omega) (by omega)

end Campaign963

namespace Campaign963

def endpointRow (B : Finset ℤ) (p y : ℤ)
    (s : ↥((B.erase p).powerset)) : ℚ :=
  let S := B.powerset.image fun t => ∑ x ∈ t, x
  let a := ∑ x ∈ s.val, x
  (if a+y ∈ S then 1 else 0) - (if a-y ∈ S then 1 else 0)

def EndpointChoice : Prop :=
  ∀ A : Finset ℤ, (∀ a ∈ A, 0 < a ∧ a % 2 = 1) → A.Nonempty →
    ∃ B ⊆ A, AddDissociated (B : Set ℤ) ∧ ∃ p ∈ B,
      LinearIndependent ℚ (fun y : ↥A => endpointRow B p y)

theorem odd_of_endpoint (h : EndpointChoice) (d : ℕ) : OddSelect d := by
  intro A hp hn
  obtain ⟨B,hB,hd,p,hpB,hi⟩ :=
    h A hp (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hn))
  refine ⟨B,hB,?_,hd⟩
  have hc : A.card ≤ 2 ^ (B.card-1) := by
    simpa [Module.finrank_pi, card_erase_of_mem hpB] using hi.fintype_card_le_finrank
  have : d < B.card-1 := lt_of_not_ge fun hle =>
    (hn.trans_le hc).not_ge (Nat.pow_le_pow_right (by decide) hle)
  omega

theorem of_endpoint (h : EndpointChoice) : RealBound := of_odd (odd_of_endpoint h)

end Campaign963
