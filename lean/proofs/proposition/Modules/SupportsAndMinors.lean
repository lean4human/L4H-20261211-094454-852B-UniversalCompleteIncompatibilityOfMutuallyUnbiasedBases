import Target

open scoped InnerProductSpace ComplexConjugate BigOperators
namespace CompleteIncompatibility

abbrev Space (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev BasisOf (d : ℕ) := OrthonormalBasis (Fin d) ℂ (Space d)

def Unbiased {d : ℕ} (a b : BasisOf d) : Prop :=
  ∀ i j, ‖⟪a i, b j⟫_ℂ‖ = (1:ℝ)/Real.sqrt d

def CoordinateSpan {d : ℕ} (b : BasisOf d) (S : Finset (Fin d)) : Submodule ℂ (Space d) :=
  Submodule.span ℂ (b '' (↑S : Set (Fin d)))

def Universal (d : ℕ) : Prop :=
  ∀ a b : BasisOf d, Unbiased a b → ∀ S T : Finset (Fin d), S.card+T.card ≤ d →
    CoordinateSpan a S ⊓ CoordinateSpan b T = ⊥

lemma mem_coordinateSpan_iff {d : ℕ} (b : BasisOf d) (S : Finset (Fin d)) (v : Space d) :
    v ∈ CoordinateSpan b S ↔ ∀ i, i ∉ S → b.repr v i = 0 := by
  change v ∈ Submodule.span ℂ (b.toBasis '' (↑S : Set (Fin d))) ↔ _
  rw [b.toBasis.mem_span_image]
  constructor
  · intro h i hi
    by_contra hn
    exact hi (h (by simpa only [Finset.mem_coe,Finsupp.mem_support_iff,
      OrthonormalBasis.coe_toBasis_repr_apply] using hn))
  · intro h i hi
    by_contra hn
    have hne : b.repr v i ≠ 0 := by simpa only [Finset.mem_coe,Finsupp.mem_support_iff,
      OrthonormalBasis.coe_toBasis_repr_apply] using hi
    exact hne (h i hn)

lemma transition_expansion {d : ℕ} (a b : BasisOf d) (T : Finset (Fin d))
    (v : Space d) (hv : v ∈ CoordinateSpan b T) (i : Fin d) :
    a.repr v i = ∑ j ∈ T, ⟪a i,b j⟫_ℂ * b.repr v j := by
  have hzero := (mem_coordinateSpan_iff b T v).mp hv
  calc
    a.repr v i = (a.repr (∑ j, b.repr v j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, ⟪a i,b j⟫_ℂ * b.repr v j := by
      simp only [OrthonormalBasis.repr_apply_apply, inner_sum, inner_smul_right, mul_comm]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ T)
      intro j _ hj
      rw [hzero j hj,mul_zero]

lemma unbiased_symm {d : ℕ} {a b : BasisOf d} (h : Unbiased a b) : Unbiased b a := by
  intro i j
  rw [← Complex.norm_conj, inner_conj_symm]
  exact h j i

lemma transition_ne_zero {d : ℕ} (hd : 0<d) {a b : BasisOf d} (h : Unbiased a b)
    (i j : Fin d) : ⟪a i,b j⟫_ℂ ≠ 0 := by
  intro hz
  have hn := h i j
  rw [hz,norm_zero] at hn
  have hpos : (0:ℝ) < 1/Real.sqrt d :=
    div_pos zero_lt_one (Real.sqrt_pos.2 (by exact_mod_cast hd))
  exact (ne_of_gt hpos) hn.symm

end CompleteIncompatibility

open scoped ComplexConjugate
namespace CompleteIncompatibility

lemma complex_eq_or_conj_of_norms (z w : ℂ)
    (h : ‖z‖ = ‖w‖) (h' : ‖1 + z‖ = ‖1 + w‖) :
    z = w ∨ z = conj w := by
  have hsq : Complex.normSq z = Complex.normSq w := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, h]
  have hsq' : Complex.normSq (1+z) = Complex.normSq (1+w) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, h']
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_add] at hsq hsq'
  have hreal : z.re = w.re := by nlinarith
  have himag : (z.im - w.im) * (z.im + w.im) = 0 := by
    rw [hreal] at hsq
    nlinarith
  rcases mul_eq_zero.mp himag with hm | hm
  · left
    exact Complex.ext hreal (by linarith)
  · right
    apply Complex.ext
    · simpa using hreal
    · simp only [Complex.conj_im]
      linarith

lemma three_on_two_circles (z : Fin 3 → ℂ)
    (h : ∀ i, ‖z i‖ = ‖z 0‖) (h' : ∀ i, ‖1 + z i‖ = ‖1 + z 0‖) :
    ∃ i j : Fin 3, i ≠ j ∧ z i = z j := by
  rcases complex_eq_or_conj_of_norms _ _ (h 1) (h' 1) with h₁ | h₁
  · exact ⟨1,0,by decide,h₁⟩
  rcases complex_eq_or_conj_of_norms _ _ (h 2) (h' 2) with h₂ | h₂
  · exact ⟨2,0,by decide,h₂⟩
  · exact ⟨1,2,by decide,h₁.trans h₂.symm⟩

lemma three_by_three_dependent_rows (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (hA : ∀ i j, ‖A i j‖ = 1) (hv : ∀ j, v j ≠ 0)
    (hker : ∀ i, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 = 0) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k, A i k = c * A j k := by
  have hne (i j : Fin 3) : A i j ≠ 0 := by
    intro h
    have e := hA i j
    rw [h,norm_zero] at e
    norm_num at e
  let a := fun i => A i 0 * v 0
  let b := fun i => A i 1 * v 1
  let c := fun i => A i 2 * v 2
  let z := fun i => b i / a i
  have ha (i : Fin 3) : a i ≠ 0 := mul_ne_zero (hne i 0) (hv 0)
  have hzn (i : Fin 3) : ‖z i‖ = ‖v 1‖ / ‖v 0‖ := by
    simp [z,a,b,hA]
  have hz₁ (i : Fin 3) : 1 + z i = -(c i / a i) := by
    have he : a i + b i + c i = 0 := hker i
    have hsum : a i + b i = -c i := eq_neg_of_add_eq_zero_left he
    change 1 + b i / a i = _
    rw [← div_self (ha i), ← add_div, hsum, neg_div]
  have hz₁n (i : Fin 3) : ‖1 + z i‖ = ‖v 2‖ / ‖v 0‖ := by
    rw [hz₁]
    simp [c,a,hA]
  obtain ⟨i,j,hij,hz⟩ := three_on_two_circles z
    (fun i => (hzn i).trans (hzn 0).symm) (fun i => (hz₁n i).trans (hz₁n 0).symm)
  let ratio := a i / a j
  have hr : ‖ratio‖ = 1 := by
    simp [ratio,a,hA,hv 0]
  have hratio : ratio * a j = a i := div_mul_cancel₀ _ (ha j)
  have hb : b i = ratio * b j := by
    have e := (div_eq_div_iff (ha i) (ha j)).mp hz
    calc
      b i = (b i * a j) / a j := (mul_div_cancel_right₀ _ (ha j)).symm
      _ = ratio * b j := by rw [e]; simp only [ratio, div_eq_mul_inv]; ring
  have hc : c i = ratio * c j := by
    have ei : a i + b i + c i = 0 := hker i
    have ej : a j + b j + c j = 0 := hker j
    rw [← hratio,hb,←mul_add] at ei
    rw [eq_neg_of_add_eq_zero_left ej, mul_neg] at ei
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg,add_comm] using ei)
  refine ⟨i,j,hij,ratio,hr,?_⟩
  have cancel (k : Fin 3) (e : A i k * v k = ratio * (A j k * v k)) :
      A i k = ratio * A j k := by
    rw [← mul_assoc] at e
    exact mul_right_cancel₀ (hv k) e
  intro k
  fin_cases k
  · exact cancel 0 hratio.symm
  · exact cancel 1 hb
  · exact cancel 2 hc

end CompleteIncompatibility

namespace CompleteIncompatibility

lemma two_coordinates_give_columns {ι : Type*} [Nonempty ι]
    (A : Matrix ι (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (hA : ∀ i j, ‖A i j‖ = 1)
    (a b : Fin 3) (hvb : v b ≠ 0)
    (hker : ∀ i, A i a * v a + A i b * v b = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, A i b = c * A i a := by
  let c := -v a / v b
  have he (i : ι) : A i b = c * A i a := by
    apply mul_right_cancel₀ hvb
    have hs := eq_neg_of_add_eq_zero_right (hker i)
    calc
      A i b * v b = -(A i a * v a) := hs
      _ = (c * A i a) * v b := by
        rw [mul_assoc, mul_comm (A i a) (v b), ← mul_assoc]
        dsimp [c]
        rw [div_mul_cancel₀ _ hvb, neg_mul, mul_comm (v a)]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hc : ‖c‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) (he i)
    simpa [hA] using h.symm
  exact ⟨c,hc,he⟩

theorem singular_unit_minor (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (hA : ∀ i j, ‖A i j‖ = 1) (hv : v ≠ 0)
    (hker : ∀ i, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 = 0) :
    (∃ i j : Fin 3, i ≠ j ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k, A i k = c * A j k) ∨
    (∃ i j : Fin 3, i ≠ j ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k, A k i = c * A k j) := by
  classical
  by_cases hvanish : ∀ j, v j ≠ 0
  · left
    exact three_by_three_dependent_rows A v hA hvanish hker
  right
  push Not at hvanish
  obtain ⟨k,hk⟩ := hvanish
  have hnz : ∃ j, v j ≠ 0 := by
    by_contra! h
    apply hv
    funext j
    exact h j
  obtain ⟨j,hj⟩ := hnz
  have hjk : j ≠ k := fun e => hj (e.symm ▸ hk)
  let a : Fin 3 := 3 - j - k
  have haj' : ∀ j k : Fin 3, j ≠ k → 3 - j - k ≠ j := by decide
  have haj : a ≠ j := haj' j k hjk
  have hindex : ∀ j k : Fin 3, j ≠ k →
      (Finset.univ : Finset (Fin 3)).erase k = {3-j-k,j} := by decide
  have he (i : Fin 3) : A i a * v a + A i j * v j = 0 := by
    have hsum : (∑ r, A i r * v r) = 0 := by
      simpa only [Fin.sum_univ_three] using hker i
    have hre := Finset.sum_erase_add (Finset.univ : Finset (Fin 3))
      (fun r => A i r * v r) (Finset.mem_univ k)
    rw [hsum, hk, mul_zero, add_zero, hindex j k hjk, Finset.sum_pair haj] at hre
    exact hre
  obtain ⟨c,hc,hh⟩ := two_coordinates_give_columns A v hA a j hj he
  exact ⟨j,a,haj.symm,c,hc,hh⟩

end CompleteIncompatibility

open scoped InnerProductSpace ComplexConjugate BigOperators
namespace CompleteIncompatibility

def HasNoZeroMinor {d : ℕ} (a b : BasisOf d) : Prop :=
  ∀ i j l m, i ≠ j → l ≠ m →
    ⟪a i,b l⟫_ℂ * ⟪a j,b m⟫_ℂ - ⟪a i,b m⟫_ℂ * ⟪a j,b l⟫_ℂ ≠ 0

lemma no_zero_minor_symm {d : ℕ} {a b : BasisOf d} (h : HasNoZeroMinor a b) :
    HasNoZeroMinor b a := by
  intro i j l m hij hlm he
  apply h l m i j hlm hij
  have hh := congrArg (starRingEnd ℂ) he
  simpa [map_sub, map_mul, inner_conj_symm, mul_comm] using hh

lemma coeff_zero_outside_pair {d : ℕ} (a b : BasisOf d)
    (S T : Finset (Fin d)) (v : Space d)
    (hvA : v ∈ CoordinateSpan a S) (hvB : v ∈ CoordinateSpan b T)
    (i : Fin d) (hi : i ∉ S) :
    ∑ j ∈ T, ⟪a i,b j⟫_ℂ * b.repr v j = 0 :=
  (transition_expansion a b T v hvB i).symm.trans ((mem_coordinateSpan_iff a S v).mp hvA i hi)

lemma span_card_small {d : ℕ} (hd : 0<d) (a b : BasisOf d) (h : Unbiased a b)
    (hm : 4 ≤ d → HasNoZeroMinor a b)
    (S T : Finset (Fin d)) (hcard : S.card+T.card ≤ d)
    (ht : T.card ≤ 2) (hts : T.card ≤ S.card) :
    CoordinateSpan a S ⊓ CoordinateSpan b T = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro v hv
  obtain ⟨hvA,hvB⟩ := hv
  rw [Submodule.mem_bot]
  apply b.repr.injective
  rw [map_zero]
  ext k
  change b.repr v k = 0
  by_cases hk : k ∉ T
  · exact (mem_coordinateSpan_iff b T v).mp hvB k hk
  · by_cases hc : T.card=1
    · obtain ⟨l,rfl⟩ := Finset.card_eq_one.mp hc
      have hil : 0 < Sᶜ.card := by
        rw [Finset.card_compl,Fintype.card_fin]
        simp at hcard
        omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hil
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      have e := coeff_zero_outside_pair a b S {l} v hvA hvB i hi'
      have hl := (mul_eq_zero.mp (by simpa using e)).resolve_left (transition_ne_zero hd h i l)
      have eq : k=l := by simpa using hk
      simpa only [eq] using hl
    · have hTp : 0 < T.card := Finset.card_pos.mpr ⟨k, not_not.mp hk⟩
      have hT2 : T.card=2 := by omega
      have hd' : 4≤d := by omega
      obtain ⟨l,m,hlm,rfl⟩ := Finset.card_eq_two.mp hT2
      have hil : 1 < Sᶜ.card := by
        rw [Finset.card_compl,Fintype.card_fin]
        simp [hlm] at hcard
        omega
      obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hil
      have ei := coeff_zero_outside_pair a b S {l,m} v hvA hvB i (Finset.mem_compl.mp hi)
      have ej := coeff_zero_outside_pair a b S {l,m} v hvA hvB j (Finset.mem_compl.mp hj)
      rw [Finset.sum_pair hlm] at ei ej
      have el : (⟪a i,b l⟫_ℂ * ⟪a j,b m⟫_ℂ - ⟪a i,b m⟫_ℂ * ⟪a j,b l⟫_ℂ) *
          b.repr v l = 0 := by
        linear_combination ⟪a j,b m⟫_ℂ * ei - ⟪a i,b m⟫_ℂ * ej
      have em : (⟪a i,b l⟫_ℂ * ⟪a j,b m⟫_ℂ - ⟪a i,b m⟫_ℂ * ⟪a j,b l⟫_ℂ) *
          b.repr v m = 0 := by
        linear_combination ⟪a i,b l⟫_ℂ * ej - ⟪a j,b l⟫_ℂ * ei
      have hn := hm hd' i j l m hij hlm
      have hk' : k=l ∨ k=m := by simpa using (not_not.mp hk)
      rcases hk' with rfl | rfl
      · exact (mul_eq_zero.mp el).resolve_left hn
      · exact (mul_eq_zero.mp em).resolve_left hn

theorem small_support_incompatible {d : ℕ} (hd : 0<d) (h5 : d≤5)
    (a b : BasisOf d) (h : Unbiased a b) (hm : 4≤d → HasNoZeroMinor a b)
    (S T : Finset (Fin d)) (hcard : S.card+T.card ≤ d) :
    CoordinateSpan a S ⊓ CoordinateSpan b T = ⊥ := by
  by_cases hn : T.card≤S.card
  · exact span_card_small hd a b h hm S T hcard (by omega) hn
  · rw [inf_comm]
    exact span_card_small hd b a (unbiased_symm h)
      (fun hh=>no_zero_minor_symm (hm hh)) T S (by omega) (by omega) (by omega)

theorem universal_two : Universal 2 := by
  intro a b h S T hc
  exact small_support_incompatible (by decide) (by decide) a b h (by omega) S T hc

theorem universal_three : Universal 3 := by
  intro a b h S T hc
  exact small_support_incompatible (by decide) (by decide) a b h (by omega) S T hc

end CompleteIncompatibility

open scoped InnerProductSpace ComplexConjugate BigOperators
namespace CompleteIncompatibility

noncomputable def scaledTransition (a b : BasisOf 5) (i j : Fin 5) : ℂ :=
  (Real.sqrt 5 : ℝ) * ⟪a i,b j⟫_ℂ

lemma scaled_unit (a b : BasisOf 5) (h : Unbiased a b) (i j : Fin 5) :
    ‖scaledTransition a b i j‖ = 1 := by
  unfold scaledTransition
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),h i j]
  norm_num

lemma scaled_conj (a b : BasisOf 5) (i j : Fin 5) :
    conj (scaledTransition a b i j) = scaledTransition b a j i := by
  simp [scaledTransition, inner_conj_symm]

lemma scaled_rows_orthogonal (a b : BasisOf 5) (i j : Fin 5) (hij : i≠j) :
    (∑ k, scaledTransition a b i k * conj (scaledTransition a b j k)) = 0 := by
  simp_rw [scaled_conj]
  unfold scaledTransition
  have hs : (∑ k, ⟪a i,b k⟫_ℂ * ⟪b k,a j⟫_ℂ) = ⟪a i,a j⟫_ℂ := by
    calc
      (∑ k, ⟪a i,b k⟫_ℂ * ⟪b k,a j⟫_ℂ) =
          ⟪a i,∑ k, ⟪b k,a j⟫_ℂ • b k⟫_ℂ := by
        simp only [inner_sum,inner_smul_right,mul_comm]
      _ = _ := by rw [b.sum_repr']
  have he (k : Fin 5) :
      ((Real.sqrt 5 : ℝ) * ⟪a i,b k⟫_ℂ) * ((Real.sqrt 5 : ℝ) * ⟪b k,a j⟫_ℂ) =
        ((Real.sqrt 5 : ℝ) : ℂ)^2 * (⟪a i,b k⟫_ℂ * ⟪b k,a j⟫_ℂ) := by ring
  simp_rw [he, ← Finset.mul_sum, hs, a.inner_eq_zero hij, mul_zero]

lemma impossible_three_equal (z : Fin 5 → ℂ) (J : Finset (Fin 5)) (c : ℂ)
    (hJ : J.card=3) (hc : ‖c‖=1) (hu : ∀ k, ‖z k‖=1)
    (hs : (∑ k, z k) = 0) (hz : ∀ k ∈ J, z k=c) : False := by
  have hj : (∑ k ∈ J, z k) = 3*c := by
    rw [Finset.sum_congr rfl hz]
    simp [hJ]
  have hcompl : (∑ k ∈ Jᶜ, z k) = -(3*c) := by
    have he := Finset.sum_compl_add_sum J z
    rw [hj,hs] at he
    exact eq_neg_of_add_eq_zero_left he
  have hbound := norm_sum_le Jᶜ z
  rw [hcompl,norm_neg,norm_mul,hc] at hbound
  simp_rw [hu] at hbound
  norm_num [Finset.card_compl,hJ] at hbound

lemma scaled_no_three_proportional (a b : BasisOf 5) (h : Unbiased a b)
    (i j : Fin 5) (hij : i≠j) (J : Finset (Fin 5)) (hJ : J.card=3)
    (c : ℂ) (hc : ‖c‖=1) (hr : ∀ k ∈ J, scaledTransition a b i k = c * scaledTransition a b j k) :
    False := by
  apply impossible_three_equal
    (fun k => scaledTransition a b i k * conj (scaledTransition a b j k)) J c hJ hc
  · intro k
    rw [norm_mul,Complex.norm_conj,scaled_unit _ _ h,scaled_unit _ _ h,one_mul]
  · exact scaled_rows_orthogonal a b i j hij
  · intro k hk
    have hunit : scaledTransition a b j k * conj (scaledTransition a b j k) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm,scaled_unit _ _ h,one_pow,Complex.ofReal_one]
    rw [hr k hk,mul_assoc,hunit,mul_one]

end CompleteIncompatibility

open scoped InnerProductSpace ComplexConjugate BigOperators
namespace CompleteIncompatibility

open Finset

lemma pair_complement_card {i j : Fin 5} (h : i≠j) : ({i,j} : Finset (Fin 5))ᶜ.card = 3 := by
  rw [card_compl,Fintype.card_fin,card_pair h]

noncomputable def complementIndex {i j : Fin 5} (h : i≠j) :
    Fin 3 ≃ {k : Fin 5 // k ∈ ({i,j} : Finset (Fin 5))ᶜ} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,pair_complement_card h])).symm

lemma two_rows_complement_kernel (a b : BasisOf 5)
    (i j l m : Fin 5) (hij : i≠j) (hlm : l≠m) (c : ℂ)
    (hc : ∀ k ∈ ({l,m} : Finset (Fin 5)), ⟪a i,b k⟫_ℂ = c * ⟪a j,b k⟫_ℂ) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      ∀ s, ∑ t, scaledTransition a b (complementIndex hij s) (complementIndex hlm t) * v t = 0 := by
  let w := a i - conj c • a j
  let R : Finset (Fin 5) := {i,j}
  let T : Finset (Fin 5) := ({l,m} : Finset (Fin 5))ᶜ
  have hwR : w ∈ CoordinateSpan a R := by
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨i,by simp [R],rfl⟩
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨j,by simp [R],rfl⟩
  have hwT : w ∈ CoordinateSpan b T := by
    apply (mem_coordinateSpan_iff b T w).2
    intro k hk
    have hk' : k∈({l,m} : Finset (Fin 5)) := by simpa only [T, mem_compl, not_not] using hk
    rw [b.repr_apply_apply]
    change ⟪b k,a i - conj c • a j⟫_ℂ = _
    have he := congrArg (starRingEnd ℂ) (hc k hk')
    simp only [map_mul,inner_conj_symm] at he
    rw [inner_sub_right,inner_smul_right,he,sub_self]
  have hw : w ≠ 0 := by
    intro he
    have hh : ⟪a i,w⟫_ℂ = 1 := by
      simp [w,a.inner_eq_zero hij]
    rw [he,inner_zero_right] at hh
    norm_num at hh
  let rows := complementIndex hij
  let cols := complementIndex hlm
  let v := fun t => b.repr w (cols t)
  refine ⟨v,?_,?_⟩
  · intro hzero
    apply hw
    apply b.repr.injective
    rw [map_zero]
    ext k
    change b.repr w k = 0
    by_cases hk : k∈T
    · obtain ⟨t,ht⟩ := cols.surjective ⟨k,hk⟩
      have ht' : (cols t : Fin 5)=k := congrArg Subtype.val ht
      have he := congrFun hzero t
      change b.repr w (cols t) = 0 at he
      simpa only [ht'] using he
    · exact (mem_coordinateSpan_iff b T w).mp hwT k hk
  · intro s
    have hr := (mem_coordinateSpan_iff a R w).mp hwR (rows s) (mem_compl.mp (rows s).property)
    rw [transition_expansion a b T w hwT] at hr
    have hs :
        (∑ t : Fin 3, ⟪a (rows s : Fin 5), b (cols t : Fin 5)⟫_ℂ * v t) = 0 := by
      rw [← hr,← Finset.sum_coe_sort T]
      exact Equiv.sum_comp cols (fun k => ⟪a (rows s : Fin 5), b (k : Fin 5)⟫_ℂ * b.repr w k)
    change (∑ t, scaledTransition a b (rows s) (cols t) * v t) = 0
    simp_rw [scaledTransition,mul_assoc,← Finset.mul_sum,hs,mul_zero]

theorem five_has_no_zero_minor (a b : BasisOf 5) (h : Unbiased a b) :
    HasNoZeroMinor a b := by
  intro i j l m hij hlm hz
  have hd := sub_eq_zero.mp hz
  have hnl := transition_ne_zero (by decide : 0<5) h j l
  have hnm := transition_ne_zero (by decide : 0<5) h j m
  let c := ⟪a i,b l⟫_ℂ / ⟪a j,b l⟫_ℂ
  have hc (k : Fin 5) (hk : k ∈ ({l,m} : Finset (Fin 5))) :
      ⟪a i,b k⟫_ℂ = c * ⟪a j,b k⟫_ℂ := by
    rcases (by simpa using hk : k=l ∨ k=m) with rfl | rfl
    · exact (div_mul_cancel₀ _ hnl).symm
    · dsimp [c]
      rw [div_mul_eq_mul_div, eq_div_iff hnl]
      exact hd.symm
  obtain ⟨v,hv,hker⟩ := two_rows_complement_kernel a b i j l m hij hlm c hc
  let rows := complementIndex hij
  let cols := complementIndex hlm
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    fun s t => scaledTransition a b (rows s) (cols t)
  have hu (s t : Fin 3) : ‖M s t‖=1 := scaled_unit a b h _ _
  have hk (s : Fin 3) : M s 0*v 0+M s 1*v 1+M s 2*v 2=0 := by
    simpa only [Fin.sum_univ_three] using hker s
  rcases singular_unit_minor M v hu hv hk with
      ⟨s,t,hst,w,hw,hp⟩ | ⟨s,t,hst,w,hw,hp⟩
  · have hne : (rows s : Fin 5) ≠ rows t :=
      fun e => hst (rows.injective (Subtype.ext e))
    apply scaled_no_three_proportional a b h _ _ hne _ (pair_complement_card hlm) w hw
    intro k hk
    obtain ⟨u,hu⟩ := cols.surjective ⟨k,hk⟩
    have he : (cols u : Fin 5)=k := congrArg Subtype.val hu
    simpa only [M,he] using hp u
  · have hne : (cols s : Fin 5) ≠ cols t :=
      fun e => hst (cols.injective (Subtype.ext e))
    apply scaled_no_three_proportional b a (unbiased_symm h) _ _ hne _
      (pair_complement_card hij) (conj w) (by simpa using hw)
    intro k hk
    obtain ⟨u,hu⟩ := rows.surjective ⟨k,hk⟩
    have he : (rows u : Fin 5)=k := congrArg Subtype.val hu
    have hh := congrArg (starRingEnd ℂ) (hp u)
    simpa only [M,he,map_mul,scaled_conj] using hh

theorem universal_five : Universal 5 := by
  intro a b h S T hc
  exact small_support_incompatible (by decide) (by decide) a b h
    (fun _ => five_has_no_zero_minor a b h) S T hc

end CompleteIncompatibility

open scoped InnerProductSpace ComplexConjugate BigOperators
namespace CompleteIncompatibility

open WithLp

noncomputable def normalizedColumn {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) : Space d :=
  toLp 2 fun i => ((Real.sqrt d : ℝ) : ℂ)⁻¹ * H i j

lemma normalized_columns_orthonormal {d : ℕ} (hd : 0<d)
    (H : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ j k, (∑ i, conj (H i j)*H i k) = if j=k then (d:ℂ) else 0) :
    Orthonormal ℂ (normalizedColumn H) := by
  rw [orthonormal_iff_ite]
  intro j k
  unfold normalizedColumn
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct
  have he (i : Fin d) :
      (((Real.sqrt d : ℝ) : ℂ)⁻¹ * H i k) *
          star (((Real.sqrt d : ℝ) : ℂ)⁻¹ * H i j) =
        (((Real.sqrt d : ℝ) : ℂ)⁻¹)^2 * (conj (H i j) * H i k) := by
    simp only [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    ring
  simp_rw [Pi.star_apply,he,← Finset.mul_sum,h j k]
  split
  · have hpos : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    have hne : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    have hsquare : ((Real.sqrt d : ℝ) : ℂ)^2 = (d:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    rw [inv_pow,hsquare,inv_mul_cancel₀ (pow_ne_zero _ hne |> fun e => hsquare ▸ e)]
  · rw [mul_zero]

noncomputable def normalizedBasis {d : ℕ} (hd : 0<d)
    (H : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ j k, (∑ i, conj (H i j)*H i k) = if j=k then (d:ℂ) else 0) : BasisOf d := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let hon := normalized_columns_orthonormal hd H h
  let bas := basisOfOrthonormalOfCardEqFinrank hon (by simp)
  exact bas.toOrthonormalBasis (by simpa [bas] using hon)

lemma normalizedBasis_apply {d : ℕ} (hd : 0<d)
    (H : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ j k, (∑ i, conj (H i j)*H i k) = if j=k then (d:ℂ) else 0)
    (j : Fin d) : normalizedBasis hd H h j = normalizedColumn H j := by
  simp [normalizedBasis]

theorem bad_hadamard {d : ℕ} (hd : 4≤d)
    (H : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ j k, (∑ i, conj (H i j)*H i k) = if j=k then (d:ℂ) else 0)
    (hunit : ∀ i j, ‖H i j‖=1)
    (i j k l : Fin d) (hij : i≠j) (hkl : k≠l)
    (hm : H i k * H j l = H i l * H j k) : ¬ Universal d := by
  intro hall
  let a := EuclideanSpace.basisFun (Fin d) ℂ
  let b := normalizedBasis (by omega) H h
  have hub : Unbiased a b := by
    intro s t
    change ‖⟪EuclideanSpace.basisFun (Fin d) ℂ s, b t⟫_ℂ‖ = _
    rw [EuclideanSpace.basisFun_inner]
    have hb : b t = normalizedColumn H t := normalizedBasis_apply _ H h _
    rw [hb]
    change ‖((Real.sqrt d : ℝ) : ℂ)⁻¹ * H s t‖ = _
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),hunit s t,mul_one,one_div]
  let S : Finset (Fin d) := {i,j}ᶜ
  let T : Finset (Fin d) := {k,l}
  let w := H i l • b k - H i k • b l
  have hcoef : b.repr w l = -H i k := by
    rw [b.repr_apply_apply]
    unfold w
    rw [inner_sub_right, inner_smul_right, inner_smul_right,
      b.inner_eq_zero hkl.symm, b.inner_eq_one, mul_zero, mul_one, zero_sub]
  have hne : H i k ≠ 0 := by
    intro hz
    have hh := hunit i k
    rw [hz,norm_zero] at hh
    norm_num at hh
  have hw : w ≠ 0 := by
    intro hw
    rw [hw,map_zero] at hcoef
    exact hne (neg_eq_zero.mp hcoef.symm)
  have hwT : w ∈ CoordinateSpan b T := by
    apply Submodule.sub_mem <;> apply Submodule.smul_mem
    · exact Submodule.subset_span ⟨k,by simp [T],rfl⟩
    · exact Submodule.subset_span ⟨l,by simp [T],rfl⟩
  have hwS : w ∈ CoordinateSpan a S := by
    apply (mem_coordinateSpan_iff a S w).2
    intro r hr
    have hr' : r∈({i,j}:Finset (Fin d)) := by
      simpa only [S,Finset.mem_compl,not_not] using hr
    have hb (t : Fin d) : b t = normalizedColumn H t := normalizedBasis_apply _ H h _
    change (EuclideanSpace.basisFun (Fin d) ℂ).repr w r = 0
    rw [EuclideanSpace.basisFun_repr]
    unfold w
    rw [hb k,hb l]
    change H i l * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * H r k) -
      H i k * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * H r l) = 0
    rcases (by simpa using hr' : r=i ∨ r=j) with rfl | rfl
    · ring
    · linear_combination -(((Real.sqrt d : ℝ) : ℂ)⁻¹) * hm
  have hcard : S.card+T.card ≤ d := by
    unfold S T
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_pair hij,Finset.card_pair hkl]
    omega
  have hh := hall a b hub S T hcard
  have hmem : w ∈ CoordinateSpan a S ⊓ CoordinateSpan b T := ⟨hwS,hwT⟩
  rw [hh,Submodule.mem_bot] at hmem
  exact hw hmem

end CompleteIncompatibility
