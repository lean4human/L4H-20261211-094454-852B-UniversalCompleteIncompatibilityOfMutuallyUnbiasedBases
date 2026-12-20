import CompositeFourier

open scoped ComplexConjugate BigOperators
namespace CompleteIncompatibility

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma quadraticChar_autocorrelation (hF : ringChar F ≠ 2) (r : F) (hr : r ≠ 0) :
    (∑ t : F, quadraticChar F t * quadraticChar F (t+r)) = -1 := by
  let χ := quadraticChar F
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic (F := F)).inv] at hj
  change (∑ x : F, χ x * χ (1-x)) = -χ (-1) at hj
  let e := Equiv.mulLeft₀ (-r) (neg_ne_zero.mpr hr)
  have hs := Equiv.sum_comp e (fun t : F => χ t * χ (t+r))
  change (∑ t : F, χ (-r*t) * χ (-r*t+r)) = _ at hs
  change (∑ t : F, χ t * χ (t+r)) = _
  rw [← hs]
  have hterm (t : F) : χ (-r*t) * χ (-r*t+r) = χ (-1) * (χ t * χ (1-t)) := by
    have hprod : -r*t+r = r*(1-t) := by ring
    have hneg : χ (-r) = χ (-1)*χ r := by rw [← map_mul, neg_one_mul]
    rw [hprod,map_mul χ (-r),map_mul χ r,hneg]
    have hr2 : χ r * χ r = 1 := by simpa only [pow_two] using quadraticChar_sq_one hr
    calc
      χ (-1) * χ r * χ t * (χ r * χ (1-t)) =
          χ (-1) * (χ r * χ r) * (χ t * χ (1-t)) := by ring
      _ = _ := by rw [hr2,mul_one]
  simp_rw [hterm,← Finset.mul_sum,hj,mul_neg]
  have hu : χ (-1) * χ (-1) = 1 := by
    simpa only [pow_two] using quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:F)≠0))
  rw [hu]

def quadℂ (t : F) : ℂ := ((quadraticChar F t : ℤ) : ℂ)

lemma quadℂ_zero : quadℂ (0:F) = 0 := by simp [quadℂ]

lemma quadℂ_real (t : F) : conj (quadℂ t) = quadℂ t := by simp [quadℂ]

lemma quadℂ_values (t : F) (ht : t≠0) : quadℂ t=1 ∨ quadℂ t=-1 := by
  rcases quadraticChar_dichotomy ht with h | h <;> simp [quadℂ,h]

lemma quadℂ_sum_zero (hF : ringChar F ≠ 2) : (∑ t : F, quadℂ t)=0 := by
  unfold quadℂ
  exact_mod_cast quadraticChar_sum_zero (F := F) hF

lemma quadℂ_sum_shift (hF : ringChar F ≠ 2) (r : F) : (∑ t : F, quadℂ (t+r))=0 := by
  exact (Equiv.sum_comp (Equiv.addRight r) quadℂ).trans (quadℂ_sum_zero hF)

lemma quadℂ_autocorrelation (hF : ringChar F ≠ 2) (r : F) (hr : r≠0) :
    (∑ t : F, quadℂ t * quadℂ (t+r)) = -1 := by
  unfold quadℂ
  exact_mod_cast quadraticChar_autocorrelation hF r hr

lemma quadℂ_neg (t : F) : quadℂ (-t) = quadℂ (-1:F)*quadℂ t := by
  simp only [quadℂ, ← Int.cast_mul, ← map_mul, neg_one_mul]

end CompleteIncompatibility

open scoped ComplexConjugate BigOperators
namespace CompleteIncompatibility

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def threeLevel (a b c : ℂ) (t : F) : ℂ :=
  a + b * quadℂ t + if t = 0 then c else 0

lemma threeLevel_zero (a b c : ℂ) :
    threeLevel a b c (0:F) = a+c := by simp [threeLevel,quadℂ_zero]

lemma threeLevel_of_ne (a b c : ℂ) (t : F) (ht : t≠0) :
    threeLevel a b c t = a+b*quadℂ t := by simp [threeLevel,ht]

theorem threeLevel_correlation (hF : ringChar F ≠ 2) (r : F) (hr : r ≠ 0)
    (a b c : ℂ) :
    (∑ t : F, threeLevel a b c t * conj (threeLevel a b c (t+r))) =
      (Fintype.card F : ℂ) * (a*conj a) - b*conj b +
        c*conj a + a*conj c + c*conj b*quadℂ r + b*conj c*quadℂ (-r) := by
  have ht (t : F) :
      threeLevel a b c t * conj (threeLevel a b c (t+r)) =
        a*conj a + a*conj b*quadℂ (t+r) + b*conj a*quadℂ t +
        b*conj b*(quadℂ t*quadℂ (t+r)) +
        (if t=0 then c*conj a+c*conj b*quadℂ r else 0) +
        (if t=-r then a*conj c+b*conj c*quadℂ (-r) else 0) := by
    by_cases h0 : t=0
    · subst t
      rw [threeLevel_zero,zero_add,threeLevel_of_ne a b c r hr,quadℂ_zero]
      have hn : (0:F) ≠ -r := ne_comm.mp (neg_ne_zero.mpr hr)
      simp only [map_add,map_mul,quadℂ_real,ite_true,ite_false,hn,mul_zero,add_zero]
      ring
    · by_cases h1 : t=-r
      · subst t
        rw [neg_add_cancel,threeLevel_zero,threeLevel_of_ne a b c _ (neg_ne_zero.mpr hr)]
        simp only [map_add,map_mul,quadℂ_zero,quadℂ_real,ite_true,ite_false,h0,mul_zero,add_zero]
        ring
      · have hs : t+r≠0 := fun he => h1 (eq_neg_of_add_eq_zero_left he)
        rw [threeLevel_of_ne a b c _ h0,threeLevel_of_ne a b c _ hs]
        simp only [map_add,map_mul,quadℂ_real,h0,h1,ite_false,add_zero]
        ring
  simp_rw [ht,Finset.sum_add_distrib,← Finset.mul_sum,quadℂ_sum_zero hF,
    quadℂ_sum_shift hF,quadℂ_autocorrelation hF r hr,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,mul_zero,add_zero]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end CompleteIncompatibility

open scoped ComplexConjugate BigOperators
namespace CompleteIncompatibility

lemma real_phase_norm (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ‖(⟨x,y⟩ : ℂ)‖ = 1 := by
  have hh : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = 1 := by
    simpa only [Complex.sq_norm,Complex.normSq_apply,←pow_two] using h
  nlinarith [norm_nonneg (⟨x,y⟩ : ℂ)]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma even_character_sequence (hF : ringChar F ≠ 2) (hneg : quadℂ (-1:F)=1) :
    ∃ (f : F → ℂ) (u : ℂ), ‖u‖=1 ∧
      (∀ t, f t=1 ∨ f t=u ∨ f t=conj u) ∧
      ∀ r : F, r≠0 → (∑ t : F, f t * conj (f (t+r)))=0 := by
  let n := Fintype.card F
  let s := Real.sqrt n
  let x : ℝ := (1+s)⁻¹
  let y : ℝ := Real.sqrt (1-x^2)
  let u : ℂ := ⟨x,y⟩
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 1+s ≠ 0 := by linarith
  have hs2 : s^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hx0 : 0≤x := inv_nonneg.mpr (by linarith)
  have hx1 : x≤1 := inv_le_one_of_one_le₀ (by linarith)
  have hy2 : y^2=1-x^2 := Real.sq_sqrt (by nlinarith)
  have hu := real_phase_norm x y (by linarith only [hy2])
  have hscale : ((n:ℝ)-1)*x^2+2*x-1=0 := by
    change ((n:ℝ)-1)*((1+s)⁻¹)^2+2*(1+s)⁻¹-1=0
    rw [← hs2]
    field_simp [hd]
    <;> ring
  let a : ℂ := (x:ℂ)
  let b : ℂ := ⟨0,y⟩
  let c : ℂ := ((1-x:ℝ):ℂ)
  refine ⟨threeLevel a b c,u,hu,?_,?_⟩
  · intro t
    by_cases ht : t=0
    · subst t
      left
      rw [threeLevel_zero]
      apply Complex.ext <;> simp [a,c]
    · rw [threeLevel_of_ne _ _ _ _ ht]
      rcases quadℂ_values t ht with hk | hk
      · right; left
        rw [hk,mul_one]
        apply Complex.ext <;> simp [a,b,u]
      · right; right
        rw [hk,mul_neg,mul_one]
        apply Complex.ext <;> simp [a,b,u]
  · intro r hr
    rw [threeLevel_correlation hF r hr,quadℂ_neg,hneg,one_mul]
    apply Complex.ext <;>
      simp [a,b,c,Complex.add_re,Complex.sub_re,Complex.mul_re,
        Complex.add_im,Complex.sub_im,Complex.mul_im]
    · nlinarith only [hy2,hscale]
    · ring

lemma odd_character_sequence (hF : ringChar F ≠ 2) (hneg : quadℂ (-1:F) = -1) :
    ∃ (f : F → ℂ) (u : ℂ), ‖u‖=1 ∧
      (∀ t, f t=1 ∨ f t=u ∨ f t=conj u) ∧
      ∀ r : F, r≠0 → (∑ t : F, f t * conj (f (t+r)))=0 := by
  let n := Fintype.card F
  let s := Real.sqrt n
  let x : ℝ := (1-n) / (1+n)
  let y : ℝ := (2*s) / (1+n)
  let u : ℂ := ⟨x,y⟩
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hdn : (1+(n:ℝ))≠0 := by linarith
  have hs2 : s^2 = n := Real.sq_sqrt hn
  have hnorm : x^2+y^2=1 := by
    dsimp only [x,y]
    field_simp [hdn]
    nlinarith only [hs2]
  have hu := real_phase_norm x y hnorm
  have hscale : (n:ℝ)*(1+x)=1-x := by
    dsimp only [x]
    field_simp [hdn]
    ring
  let a : ℂ := ⟨(1+x)/2,y/2⟩
  let b : ℂ := ⟨(1-x)/2,-y/2⟩
  refine ⟨threeLevel a b b,u,hu,?_,?_⟩
  · intro t
    by_cases ht : t=0
    · subst t
      left
      rw [threeLevel_zero]
      apply Complex.ext <;> simp [a,b] <;> ring
    · rw [threeLevel_of_ne _ _ _ _ ht]
      rcases quadℂ_values t ht with hk | hk
      · left
        rw [hk,mul_one]
        apply Complex.ext <;> simp [a,b] <;> ring
      · right; left
        rw [hk,mul_neg,mul_one]
        apply Complex.ext <;> simp [a,b,u] <;> ring
  · intro r hr
    rw [threeLevel_correlation hF r hr,quadℂ_neg,hneg,neg_one_mul,mul_neg,add_neg_cancel_right]
    have hA : a*conj a = ((1+x)/2:ℝ) := by
      apply Complex.ext <;> simp [a,Complex.mul_re,Complex.mul_im] <;> nlinarith only [hnorm]
    have hB : b*conj b = ((1-x)/2:ℝ) := by
      apply Complex.ext <;> simp [b,Complex.mul_re,Complex.mul_im] <;> nlinarith only [hnorm]
    have hAB : b*conj a + a*conj b = 0 := by
      apply Complex.ext <;>
        simp [a,b,Complex.mul_re,Complex.mul_im] <;> nlinarith only [hnorm]
    rw [add_assoc, hAB, add_zero,hA,hB]
    apply Complex.ext <;> simp [Complex.mul_re] <;> nlinarith only [hscale]

end CompleteIncompatibility

open scoped ComplexConjugate BigOperators
namespace CompleteIncompatibility

lemma phase_mul_conj_one (u : ℂ) (hu : ‖u‖=1) : u*conj u=1 := by
  rw [Complex.mul_conj,←Complex.sq_norm,hu,one_pow,Complex.ofReal_one]

noncomputable def phaseRatios (u : ℂ) : Finset ℂ := by
  classical
  exact {1,u,conj u,u*u,conj u*conj u}

lemma phaseRatios_card (u : ℂ) : (phaseRatios u).card ≤ 5 := by
  classical
  unfold phaseRatios
  calc
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ 5 := by
      have h₁ := Finset.card_insert_le u ({conj u,u*u,conj u*conj u} : Finset ℂ)
      have h₂ := Finset.card_insert_le (conj u) ({u*u,conj u*conj u} : Finset ℂ)
      have h₃ := Finset.card_insert_le (u*u) ({conj u*conj u} : Finset ℂ)
      rw [Finset.card_singleton] at h₃
      omega

lemma phaseRatios_mem (u v w : ℂ) (hu : ‖u‖=1)
    (hv : v=1 ∨ v=u ∨ v=conj u) (hw : w=1 ∨ w=u ∨ w=conj u) :
    v*conj w ∈ phaseRatios u := by
  classical
  have he := phase_mul_conj_one u hu
  have hs : conj u*u=1 := by rw [mul_comm, he]
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp [phaseRatios,he,hs]

noncomputable def circulantTable (d : ℕ) [NeZero d] (f : ZMod d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => f (ZMod.finEquiv d i - ZMod.finEquiv d j)

lemma circulant_column_gram (d : ℕ) [NeZero d] (f : ZMod d → ℂ)
    (hu : ∀ t, ‖f t‖=1)
    (hc : ∀ r : ZMod d, r ≠ 0 → (∑ t, f t*conj (f (t+r)))=0)
    (j k : Fin d) :
    (∑ i, conj (circulantTable d f i j) * circulantTable d f i k) =
      if j=k then (d:ℂ) else 0 := by
  by_cases hj : j=k
  · subst k
    have hU (i : Fin d) :
        conj (circulantTable d f i j) * circulantTable d f i j = 1 := by
      rw [mul_comm]
      exact phase_mul_conj_one _ (hu _)
    simp [hU]
  · rw [ite_eq_right hj]
    let e := ZMod.finEquiv d
    let t : ZMod d := e k-e j
    let E := e.toEquiv.trans (Equiv.addRight (-(e k)))
    have ht : t ≠ 0 := fun he => hj (e.injective (sub_eq_zero.mp he).symm)
    have he (i : Fin d) : E i = e i-e k := by
      change e i + -(e k) = e i-e k
      rw [sub_eq_add_neg]
    have he' (i : Fin d) : E i+t=e i-e j := by rw [he]; dsimp [t]; ring
    have hs := Equiv.sum_comp E (fun i => f i * conj (f (i+t)))
    have hEq (i : Fin d) : conj (circulantTable d f i j) * circulantTable d f i k =
        f (E i)*conj (f (E i+t)) := by
      rw [he',he]
      exact mul_comm _ _
    simp_rw [hEq]
    exact hs.trans (hc _ ht)

lemma bad_circulant (d : ℕ) (hd : 7≤d) [NeZero d] (f : ZMod d → ℂ) (u : ℂ)
    (hu : ‖u‖=1)
    (hf : ∀ t, f t=1 ∨ f t=u ∨ f t=conj u)
    (hc : ∀ r : ZMod d, r≠0 → (∑ t, f t*conj (f (t+r)))=0) : ¬ Universal d := by
  let H := circulantTable d f
  have hnorm (t : ZMod d) : ‖f t‖=1 := by
    rcases hf t with h | h | h <;> simp [h,hu]
  have hU (i j : Fin d) : ‖H i j‖=1 := hnorm _
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i≠j := by
    intro h
    have he := congrArg Fin.val h
    change 0=1 at he
    omega
  let ratio (k : Fin d) : phaseRatios u :=
    ⟨H i k*conj (H j k),phaseRatios_mem u _ _ hu (hf _) (hf _)⟩
  have hn : ¬Function.Injective ratio := by
    intro h
    have hh := Fintype.card_le_of_injective ratio h
    rw [Fintype.card_fin,Fintype.card_coe] at hh
    have hcard := phaseRatios_card u
    omega
  have hcollision : ∃ k l : Fin d, k≠l ∧ ratio k=ratio l := by
    by_contra! hh
    exact hn (fun k l he => of_not_not (fun hne => hh k l hne he))
  obtain ⟨k,l,hkl,hr⟩ := hcollision
  have he := congrArg Subtype.val hr
  change H i k*conj (H j k) = H i l*conj (H j l) at he
  have hk' := phase_mul_conj_one _ (hU j k)
  have hl' := phase_mul_conj_one _ (hU j l)
  have hm : H i k*H j l=H i l*H j k := by
    calc
      H i k*H j l = (H i k*conj (H j k)) * (H j k*H j l) := by
        linear_combination -(H i k*H j l) * hk'
      _ = (H i l*conj (H j l)) * (H j k*H j l) := by rw [he]
      _ = H i l*H j k := by linear_combination (H i l*H j k) * hl'
  exact bad_hadamard (by omega) H (circulant_column_gram d f hnorm hc) hU i j k l hij hkl hm

theorem bad_large_prime (p : ℕ) (hp : Nat.Prime p) (hp7 : 7≤p) : ¬ Universal p := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨by omega⟩
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  rcases quadℂ_values (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero) with he | ho
  · obtain ⟨f,u,hu,hf,hc⟩ := even_character_sequence hF he
    exact bad_circulant p hp7 f u hu hf hc
  · obtain ⟨f,u,hu,hf,hc⟩ := odd_character_sequence hF ho
    exact bad_circulant p hp7 f u hu hf hc

end CompleteIncompatibility
