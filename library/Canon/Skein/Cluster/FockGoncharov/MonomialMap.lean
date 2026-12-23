import Canon.Skein.Cluster.FockGoncharov.PositiveSpace


noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

def PositiveTorus.MonomialPositiveMap : Prop :=
  ∀ (H₁ H₂ : PositiveTorus) (φ : H₂.Λ →+ H₁.Λ),
    ∃ F : PositiveMap H₁ H₂, ∀ v, F.pullback (H₂.character v) = H₁.character (φ v)

namespace latticeTorus

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₁]
  [Module.Free ℤ Λ₂] (φ : Λ₂ →+ Λ₁)

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
theorem coeff_mul_nonneg_of_nonneg {a b : AddMonoidAlgebra ℚ Λ₂} (ha : ∀ v, 0 ≤ a.coeff v)
    (hb : ∀ v, 0 ≤ b.coeff v) (v : Λ₂) : 0 ≤ (a * b).coeff v := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun m₁ _ => Finset.sum_nonneg fun m₂ _ => ?_
  dsimp only
  split_ifs
  exacts [mul_nonneg (ha m₁) (hb m₂), le_rfl]

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
theorem coeff_mapDomain_nonneg {a : AddMonoidAlgebra ℚ Λ₂} (ha : ∀ v, 0 ≤ a.coeff v) (w : Λ₁) :
    0 ≤ (AddMonoidAlgebra.mapDomain φ a).coeff w := by
  classical
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finset.sum_nonneg fun v _ => ?_
  dsimp only
  rw [Finsupp.single_apply]
  split_ifs
  exacts [ha v, le_rfl]

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
theorem mapDomain_ne_zero {a : AddMonoidAlgebra ℚ Λ₂} (ha0 : a ≠ 0) (ha : ∀ v, 0 ≤ a.coeff v) :
    AddMonoidAlgebra.mapDomain φ a ≠ 0 := by
  intro h
  have hsum : (AddMonoidAlgebra.mapDomain φ a).coeff.sum (fun _ r => r) =
      a.coeff.sum (fun _ r => r) := by
    rw [AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index, Finsupp.sum] at hsum
  have hne : a.coeff ≠ 0 := fun h0 => ha0 (AddMonoidAlgebra.coeff_eq_zero.mp h0)
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hne
  exact Finsupp.mem_support_iff.1 hv
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 hsum.symm v hv)

def monomialRingHom : AddMonoidAlgebra ℚ Λ₂ →+* (torusScheme ℚ Λ₁).functionField :=
  (algebraMap (AddMonoidAlgebra ℚ Λ₁) _).comp (AddMonoidAlgebra.mapDomainRingHom ℚ φ)

omit [Module.Free ℤ Λ₂] in
theorem monomialRingHom_apply (a : AddMonoidAlgebra ℚ Λ₂) :
    monomialRingHom φ a = algebraMap _ _ (AddMonoidAlgebra.mapDomain φ a) := rfl

omit [Module.Free ℤ Λ₂] in
theorem monomialRingHom_ne_zero {b : AddMonoidAlgebra ℚ Λ₂} (hb : b ≠ 0)
    (hb' : ∀ v, 0 ≤ b.coeff v) : monomialRingHom φ b ≠ 0 := by
  rw [monomialRingHom_apply, ← map_zero (algebraMap (AddMonoidAlgebra ℚ Λ₁) _)]
  exact (IsFractionRing.injective _ _).ne (mapDomain_ne_zero φ hb hb')

omit [Module.Free ℤ Λ₁] in
theorem exists_rep (f : positiveRationalFunctions Λ₂) :
    ∃ p : AddMonoidAlgebra ℚ Λ₂ × AddMonoidAlgebra ℚ Λ₂, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      (∀ v, 0 ≤ p.1.coeff v) ∧ (∀ v, 0 ≤ p.2.coeff v) ∧
      (f : (torusScheme ℚ Λ₂).functionField) * algebraMap _ _ p.2 = algebraMap _ _ p.1 := by
  obtain ⟨a, b, h⟩ := f.2
  exact ⟨(a, b), h⟩

def monomialPositivePullback (f : positiveRationalFunctions Λ₂) :
    (torusScheme ℚ Λ₁).functionField :=
  monomialRingHom φ (exists_rep f).choose.1 / monomialRingHom φ (exists_rep f).choose.2

theorem monomialPositivePullback_eq (f : positiveRationalFunctions Λ₂)
    {a b : AddMonoidAlgebra ℚ Λ₂} (hb : b ≠ 0) (hb' : ∀ v, 0 ≤ b.coeff v)
    (h : (f : (torusScheme ℚ Λ₂).functionField) * algebraMap _ _ b = algebraMap _ _ a) :
    monomialPositivePullback φ f = monomialRingHom φ a / monomialRingHom φ b := by
  obtain ⟨-, hb₀, -, hb₀', h₀⟩ := (exists_rep f).choose_spec
  have key : (exists_rep f).choose.1 * b = a * (exists_rep f).choose.2 :=
    IsFractionRing.injective (AddMonoidAlgebra ℚ Λ₂) (torusScheme ℚ Λ₂).functionField <| by
      rw [map_mul, map_mul, ← h, ← h₀]
      ring
  rw [monomialPositivePullback, div_eq_div_iff (monomialRingHom_ne_zero φ hb₀ hb₀')
    (monomialRingHom_ne_zero φ hb hb'), ← map_mul, ← map_mul, key]

theorem monomialPositivePullback_mem (f : positiveRationalFunctions Λ₂) :
    monomialPositivePullback φ f ∈ positiveRationalFunctions Λ₁ := by
  obtain ⟨ha₀, hb₀, ha₀', hb₀', -⟩ := (exists_rep f).choose_spec
  refine ⟨_, _, mapDomain_ne_zero φ ha₀ ha₀', mapDomain_ne_zero φ hb₀ hb₀',
    coeff_mapDomain_nonneg φ ha₀', coeff_mapDomain_nonneg φ hb₀', ?_⟩
  rw [monomialPositivePullback, ← monomialRingHom_apply, ← monomialRingHom_apply,
    div_mul_cancel₀ _ (monomialRingHom_ne_zero φ hb₀ hb₀')]

end latticeTorus

namespace latticeTorus

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

theorem algebraMap_mem_of_nonneg {a : AddMonoidAlgebra ℚ Λ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) :
    algebraMap _ (torusScheme ℚ Λ).functionField a ∈ positiveRationalFunctions Λ := by
  classical
  refine ⟨a, 1, ha, one_ne_zero, ha', fun v => ?_, by rw [map_one, mul_one]⟩
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

omit [AddCommGroup Λ] [Module.Free ℤ Λ] in
theorem coeff_single_nonneg (m : Λ) {r : ℚ} (hr : 0 ≤ r) (v : Λ) :
    0 ≤ (AddMonoidAlgebra.single m r).coeff v := by
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  exacts [hr, le_rfl]

end latticeTorus

namespace PositiveMap

open latticeTorus

variable {H₁ H₂ : PositiveTorus}

theorem ext_character (F G : PositiveMap H₁ H₂)
    (h : ∀ v, F.pullback (H₂.character v) = G.pullback (H₂.character v)) : F = G := by
  classical
  set ι := algebraMap (AddMonoidAlgebra ℚ H₂.Λ) (torusScheme ℚ H₂.Λ).functionField with hι
  let E : AddMonoidAlgebra ℚ H₂.Λ → Prop := fun a => ∀ ha : ι a ∈ H₂.positiveFunctions,
    F.pullback ⟨ι a, ha⟩ = G.pullback ⟨ι a, ha⟩
  have hmem (m : H₂.Λ) {r : ℚ} (hr : 0 < r) : ι (.single m r) ∈ H₂.positiveFunctions :=
    algebraMap_mem_of_nonneg (AddMonoidAlgebra.single_ne_zero.mpr hr.ne')
      (coeff_single_nonneg m hr.le)
  have hX (m : H₂.Λ) : E (.single m 1) := fun _ => h m
  have hnat (n : ℕ) (hn : 0 < n) : E (.single 0 (n : ℚ)) := by
    induction n, hn using Nat.le_induction with
    | base => exact_mod_cast hX 0
    | succ n hn ih =>
      intro ha
      have e : ι (.single 0 ((n + 1 : ℕ) : ℚ)) = ι (.single 0 (n : ℚ)) + ι (.single 0 1) := by
        rw [← map_add, ← AddMonoidAlgebra.single_add, Nat.cast_succ]
      have hn' : (0 : ℚ) < n := by exact_mod_cast hn
      apply Subtype.ext
      rw [F.map_add' ⟨_, hmem 0 hn'⟩ ⟨_, hmem 0 one_pos⟩ ⟨_, ha⟩ e,
        G.map_add' ⟨_, hmem 0 hn'⟩ ⟨_, hmem 0 one_pos⟩ ⟨_, ha⟩ e, ih, hX 0]
  have hconst (r : ℚ) (hr : 0 < r) : E (.single 0 r) := by
    intro ha
    have hnum : 0 < r.num.toNat := by
      have := Rat.num_pos.2 hr
      omega
    have hp : ((r.num.toNat : ℕ) : ℚ) = r.den * r := by
      rw [mul_comm, Rat.mul_den_eq_num]
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 hr).le
    have e : ι (.single 0 ((r.num.toNat : ℕ) : ℚ)) =
        ι (.single 0 (r.den : ℚ)) * ι (.single 0 r) := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, hp]
    have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    have hF := F.map_mul' ⟨_, hmem 0 hd⟩ ⟨_, ha⟩ ⟨_, hmem 0 (by exact_mod_cast hnum)⟩ e
    have hG := G.map_mul' ⟨_, hmem 0 hd⟩ ⟨_, ha⟩ ⟨_, hmem 0 (by exact_mod_cast hnum)⟩ e
    rw [hnat _ hnum, hnat _ r.den_pos, hG] at hF
    apply Subtype.ext
    exact (mul_left_cancel₀ (ne_zero_of_mem_positiveRationalFunctions
      (G.pullback ⟨_, hmem 0 hd⟩).2) hF).symm
  have hmono (m : H₂.Λ) (r : ℚ) (hr : 0 < r) : E (.single m r) := by
    intro ha
    have e : ι (.single m r) = ι (.single 0 r) * ι (.single m 1) := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    apply Subtype.ext
    rw [F.map_mul' ⟨_, hmem 0 hr⟩ ⟨_, hmem m one_pos⟩ ⟨_, ha⟩ e,
      G.map_mul' ⟨_, hmem 0 hr⟩ ⟨_, hmem m one_pos⟩ ⟨_, ha⟩ e, hconst r hr, hX m]
  have hpoly (a : AddMonoidAlgebra ℚ H₂.Λ) (ha' : ∀ v, 0 ≤ a.coeff v) : a = 0 ∨ E a := by
    induction a using AddMonoidAlgebra.induction with
    | zero => exact .inl rfl
    | single_add m r x hm hr ih =>
      have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      have hr' : 0 < r := by
        have := ha' m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, hxm, add_zero] at this
        exact lt_of_le_of_ne this (Ne.symm hr)
      have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
        by_cases hv : v = m
        · rw [hv, hxm]
        · have := ha' v
          rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hv, zero_add] at this
      right
      rcases ih hx with rfl | hE
      · simp only [add_zero]
        exact hmono m r hr'
      · intro ha
        have e : ι (.single m r + x) = ι (.single m r) + ι x := map_add _ _ _
        by_cases hx0 : x = 0
        · subst hx0
          simp only [add_zero] at ha ⊢
          exact hmono m r hr' ha
        have hxmem := algebraMap_mem_of_nonneg hx0 hx
        apply Subtype.ext
        rw [F.map_add' ⟨_, hmem m hr'⟩ ⟨_, hxmem⟩ ⟨_, ha⟩ e,
          G.map_add' ⟨_, hmem m hr'⟩ ⟨_, hxmem⟩ ⟨_, ha⟩ e, hmono m r hr', hE]
  apply PositiveMap.ext
  funext f
  obtain ⟨a, b, ha, hb, ha', hb', hab⟩ := f.2
  have hamem := algebraMap_mem_of_nonneg ha ha'
  have hbmem := algebraMap_mem_of_nonneg hb hb'
  have hF := F.map_mul' f ⟨_, hbmem⟩ ⟨_, hamem⟩ hab.symm
  have hG := G.map_mul' f ⟨_, hbmem⟩ ⟨_, hamem⟩ hab.symm
  rw [(hpoly a ha').resolve_left ha, (hpoly b hb').resolve_left hb, hG] at hF
  apply Subtype.ext
  exact (mul_right_cancel₀ (ne_zero_of_mem_positiveRationalFunctions
    (G.pullback ⟨_, hbmem⟩).2) hF).symm

end PositiveMap

namespace PositiveTorus

open latticeTorus

variable {H₁ H₂ : PositiveTorus} (φ : H₂.Λ →+ H₁.Λ)

def monomialMap : PositiveMap H₁ H₂ where
  pullback f := ⟨monomialPositivePullback φ f, monomialPositivePullback_mem φ f⟩
  map_add' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hbf', hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hbg', hg⟩ := g.2
    have hh : (h : (torusScheme ℚ H₂.Λ).functionField) * algebraMap _ _ (bf * bg) =
        algebraMap _ _ (af * bg + ag * bf) := by
      rw [e, map_mul, map_add, map_mul, map_mul, ← hf, ← hg]
      ring
    have hf0 := monomialRingHom_ne_zero φ hbf hbf'
    have hg0 := monomialRingHom_ne_zero φ hbg hbg'
    simp only
    rw [monomialPositivePullback_eq φ h (mul_ne_zero hbf hbg)
        (coeff_mul_nonneg_of_nonneg hbf' hbg') hh, monomialPositivePullback_eq φ f hbf hbf' hf,
      monomialPositivePullback_eq φ g hbg hbg' hg, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ hf0 hg0]
    ring
  map_mul' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hbf', hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hbg', hg⟩ := g.2
    have hh : (h : (torusScheme ℚ H₂.Λ).functionField) * algebraMap _ _ (bf * bg) =
        algebraMap _ _ (af * ag) := by
      rw [e, map_mul, map_mul, ← hf, ← hg]
      ring
    simp only
    rw [monomialPositivePullback_eq φ h (mul_ne_zero hbf hbg)
        (coeff_mul_nonneg_of_nonneg hbf' hbg') hh, monomialPositivePullback_eq φ f hbf hbf' hf,
      monomialPositivePullback_eq φ g hbg hbg' hg, map_mul, map_mul, div_mul_div_comm]

theorem monomialMap_character (v : H₂.Λ) :
    (monomialMap φ).pullback (H₂.character v) = H₁.character (φ v) := by
  apply Subtype.ext
  change monomialPositivePullback φ (H₂.character v) = _
  rw [monomialPositivePullback_eq φ (H₂.character v) (a := .single v 1) (b := 1) one_ne_zero
    (fun w => ?_) (by rw [map_one, mul_one]; rfl), map_one, div_one, monomialRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  · rfl
  · classical
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num

theorem monomialMap_id (H : PositiveTorus) : monomialMap (AddMonoidHom.id H.Λ) = 𝟙 H :=
  PositiveMap.ext_character _ _ fun v => by
    rw [monomialMap_character, AddMonoidHom.id_apply]
    rfl

theorem monomialMap_comp {H₃ : PositiveTorus} (ψ : H₃.Λ →+ H₂.Λ) :
    monomialMap (φ.comp ψ) =
      CategoryStruct.comp (obj := PositiveTorus) (X := H₁) (Y := H₂) (Z := H₃)
        (monomialMap φ) (monomialMap ψ) :=
  PositiveMap.ext_character _ _ fun v => by
    change _ = (monomialMap φ).pullback ((monomialMap ψ).pullback (H₃.character v))
    rw [monomialMap_character, monomialMap_character, monomialMap_character,
      AddMonoidHom.comp_apply]

theorem monomialPositiveMap : MonomialPositiveMap :=
  fun _ _ φ => ⟨monomialMap φ, monomialMap_character φ⟩

end PositiveTorus

end AlgebraicGeometry
