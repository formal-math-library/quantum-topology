import Canon.Lemmas.Soergel.Singular.PolynomialAction
import Canon.Soergel.Singular.BraidComplex

/-!
# Isomorphisms and homotopies of complexes of bimodules

Maps, isomorphisms and homotopy equivalences of complexes of bimodules over weighted polynomial
rings, homotopic endomorphisms, and their behaviour under the tensor product; complexes whose
colours on the right are given by equal families.
-/

noncomputable section

namespace Soergel.BraidComplexSanity

open Singular GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}

/-- A linear map of complexes of bimodules that commutes with the variables of both sides, raises
the internal degree by `p` and the homological degree by `q`. -/
def IsBimoduleMap (M N : GradedBimoduleComplex k wl wr) (p q : ℤ)
    (f : M.carrier →ₗ[k] N.carrier) : Prop :=
  (∀ x m, f (M.xl x m) = N.xl x (f m)) ∧ (∀ y m, f (M.xr y m) = N.xr y (f m)) ∧
    ∀ a b m, m ∈ M.piece a b → f m ∈ N.piece (a + p) (b + q)

/-- An isomorphism of complexes of bimodules. -/
def IsIsomorphic (M N : GradedBimoduleComplex k wl wr) : Prop :=
  ∃ e : M.carrier ≃ₗ[k] N.carrier, IsBimoduleMap M N 0 0 e.toLinearMap ∧
    IsBimoduleMap N M 0 0 e.symm.toLinearMap ∧ ∀ m, e (M.d m) = N.d (e m)

theorem isBimoduleMap_of {M N : GradedBimoduleComplex k wl wr} {p q : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N p q f) : IsBimoduleMap M N p q f :=
  ⟨hf.xl, hf.xr, hf.mem⟩

theorem IsBimoduleMap.isBimodHom {M N : GradedBimoduleComplex k wl wr} {p q : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimoduleMap M N p q f) : IsBimodHom M N p q f :=
  ⟨hf.1, hf.2.1, hf.2.2⟩

theorem isIsomorphic_of_equiv {M N : GradedBimoduleComplex k wl wr}
    (e : M.carrier ≃ₗ[k] N.carrier) (he : IsBimodHom M N 0 0 e.toLinearMap)
    (hd : ∀ m, e (M.d m) = N.d (e m)) : IsIsomorphic M N :=
  ⟨e, isBimoduleMap_of he, isBimoduleMap_of he.symm, hd⟩

theorem IsIsomorphic.trans {M N P : GradedBimoduleComplex k wl wr} (h : IsIsomorphic M N)
    (h' : IsIsomorphic N P) : IsIsomorphic M P := by
  obtain ⟨e, he, -, hd⟩ := h
  obtain ⟨e', he', -, hd'⟩ := h'
  exact isIsomorphic_of_equiv (e.trans e')
    ((he'.isBimodHom.comp he.isBimodHom).congr_deg (add_zero 0) (add_zero 0))
    fun m => by simp [hd, hd']

/-- A first factor may be put in front of an isomorphism. -/
theorem IsIsomorphic.tensor {ρ : Type} {wm : ρ → ℤ} (L : GradedBimoduleComplex k wm wl)
    {M N : GradedBimoduleComplex k wl wr} (h : IsIsomorphic M N) :
    IsIsomorphic (L.tensor M) (L.tensor N) := by
  obtain ⟨e, he, he', hd⟩ := h
  let f := GradedBimoduleComplex.tensorMap LinearMap.id e.toLinearMap (IsBimodHom.id L).xr he.1
  let g := GradedBimoduleComplex.tensorMap LinearMap.id e.symm.toLinearMap
    (IsBimodHom.id L).xr he'.1
  have hf : ∀ m m', f (tmul L M m m') = tmul L N m (e m') := fun m m' => rfl
  have hg : ∀ m m', g (tmul L N m m') = tmul L M m (e.symm m') := fun m m' => rfl
  refine isIsomorphic_of_equiv (LinearEquiv.ofLinearMap f g (tensor_ext _ _ fun m m' => ?_)
    (tensor_ext _ _ fun m m' => ?_))
    (((IsBimodHom.id L).tensorMap he.isBimodHom).congr_deg (add_zero 0) (add_zero 0))
    fun t => LinearMap.congr_fun (f := f ∘ₗ (L.tensor M).d) (g := (L.tensor N).d ∘ₗ f)
      (tensor_ext _ _ fun m m' => ?_) t
  · simp [hf, hg]
  · simp [hf, hg]
  · simp [hf, tensor_d_tmul, hd]

theorem isIsomorphic_leftUnit (M : GradedBimoduleComplex k wl wr) :
    IsIsomorphic M ((regularGraded k wl).tensor M) :=
  isIsomorphic_of_equiv (leftUnitEquiv M)
    { xl := fun i m => by
        change tmul _ M (ofPoly k _ 1) (M.xl i m) = tmul _ M ((regularGraded k _).xl i _) m
        rw [← xr_tmul]
        rfl
      xr := fun _ _ => rfl
      mem := fun p q m hm => by
        rw [add_zero, add_zero]
        have := tmul_mem_piece (regularGraded k _) M ofPoly_one_mem hm
        rwa [zero_add, zero_add] at this }
    fun m => by
      change tmul _ M (ofPoly k _ 1) (M.d m) =
        ((regularGraded k _).tensor M).d (tmul _ M (ofPoly k _ 1) m)
      rw [tensor_d_tmul, sign_ofPoly_one, regular_d, zero_tmul, zero_add]

theorem isIsomorphic_rightUnit (M : GradedBimoduleComplex k wl wr) :
    IsIsomorphic (M.tensor (regularGraded k wr)) M := by
  have he : IsBimodHom M (M.tensor (regularGraded k wr)) 0 0 (rightUnitEquiv M).toLinearMap :=
    { xl := fun _ _ => rfl
      xr := fun j m => by
        change tmul M _ (M.xr j m) (ofPoly k _ 1) = tmul M _ m ((regularGraded k _).xr j _)
        rw [xr_tmul]
        rfl
      mem := fun p q m hm => by
        rw [add_zero, add_zero]
        have := tmul_mem_piece M (regularGraded k _) hm ofPoly_one_mem
        rwa [add_zero, add_zero] at this }
  refine isIsomorphic_of_equiv (rightUnitEquiv M).symm he.symm fun t => ?_
  obtain ⟨m, rfl⟩ := (rightUnitEquiv M).surjective t
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  change (M.tensor _).d (tmul M _ m (ofPoly k _ 1)) = tmul M _ (M.d m) (ofPoly k _ 1)
  rw [tensor_d_tmul, regular_d, tmul_zero, add_zero]

theorem isIsomorphic_assoc {ρ σ : Type} {wm : ρ → ℤ} {wn : σ → ℤ}
    (M : GradedBimoduleComplex k wm wn) (N : GradedBimoduleComplex k wn wl)
    (P : GradedBimoduleComplex k wl wr) :
    IsIsomorphic (M.tensor (N.tensor P)) ((M.tensor N).tensor P) := by
  refine isIsomorphic_of_equiv (assocEquiv M N P).symm
    ⟨fun i t => ?_, fun i t => ?_, fun a b t ht => ?_⟩ fun t => ?_
  · exact LinearMap.congr_fun (tensor_ext_right M N P
      (f := (assocEquiv M N P).symm.toLinearMap ∘ₗ (M.tensor (N.tensor P)).xl i)
      (g := ((M.tensor N).tensor P).xl i ∘ₗ (assocEquiv M N P).symm.toLinearMap)
      fun m m' p => rfl) t
  · exact LinearMap.congr_fun (tensor_ext_right M N P
      (f := (assocEquiv M N P).symm.toLinearMap ∘ₗ (M.tensor (N.tensor P)).xr i)
      (g := ((M.tensor N).tensor P).xr i ∘ₗ (assocEquiv M N P).symm.toLinearMap)
      fun m m' p => rfl) t
  · rw [add_zero, add_zero]
    refine tensor_piece_le M (N.tensor P)
      (S := (((M.tensor N).tensor P).piece a b).comap (assocEquiv M N P).symm.toLinearMap) ?_ ht
    intro p q m u hm hu
    refine tensor_piece_le N P (S := (((M.tensor N).tensor P).piece a b).comap
      ((assocEquiv M N P).symm.toLinearMap ∘ₗ tmulₗ M (N.tensor P) m)) ?_ hu
    intro p' q' m' x hm' hx
    have h := tmul_mem_piece (M.tensor N) P (tmul_mem_piece M N hm hm') hx
    rw [show p + p' + (a - p - p') = a by ring, show q + q' + (b - q - q') = b by ring] at h
    exact h
  · have hs : ∀ m m' p, (assocEquiv M N P).symm (tmul M (N.tensor P) m (tmul N P m' p)) =
      tmul (M.tensor N) P (tmul M N m m') p := fun m m' p => rfl
    exact LinearMap.congr_fun (tensor_ext_right M N P
      (f := (assocEquiv M N P).symm.toLinearMap ∘ₗ (M.tensor (N.tensor P)).d)
      (g := ((M.tensor N).tensor P).d ∘ₗ (assocEquiv M N P).symm.toLinearMap)
      fun m m' p => by
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_d_tmul,
          tensor_sign_tmul, add_tmul, tmul_add, map_add, hs]
        abel) t

/-- Two complexes of bimodules are homotopy equivalent. -/
def AreHomotopyEquivalent (M N : GradedBimoduleComplex k wl wr) : Prop :=
  ∃ (f : M.carrier →ₗ[k] N.carrier) (g : N.carrier →ₗ[k] M.carrier)
    (h : M.carrier →ₗ[k] M.carrier) (h' : N.carrier →ₗ[k] N.carrier),
    IsBimoduleMap M N 0 0 f ∧ IsBimoduleMap N M 0 0 g ∧ IsBimoduleMap M M 0 (-1) h ∧
    IsBimoduleMap N N 0 (-1) h' ∧ f ∘ₗ M.d = N.d ∘ₗ f ∧ g ∘ₗ N.d = M.d ∘ₗ g ∧
    g ∘ₗ f - LinearMap.id = M.d ∘ₗ h + h ∘ₗ M.d ∧
    f ∘ₗ g - LinearMap.id = N.d ∘ₗ h' + h' ∘ₗ N.d

theorem areHomotopyEquivalent_iff {M N : GradedBimoduleComplex k wl wr} :
    AreHomotopyEquivalent M N ↔ HtpyEquiv M N := by
  constructor
  · rintro ⟨f, g, h, h', hf, hg, hh, hh', h₁, h₂, h₃, h₄⟩
    exact ⟨⟨f, g, h, h', hf.isBimodHom, hg.isBimodHom, hh.isBimodHom, hh'.isBimodHom,
      LinearMap.congr_fun h₁, LinearMap.congr_fun h₂, LinearMap.congr_fun h₃,
      LinearMap.congr_fun h₄⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.f, e.g, e.h, e.h', isBimoduleMap_of e.hf, isBimoduleMap_of e.hg,
      isBimoduleMap_of e.hh, isBimoduleMap_of e.hh', LinearMap.ext e.f_d, LinearMap.ext e.g_d,
      LinearMap.ext e.gf, LinearMap.ext e.fg⟩

/-- Two maps of degree two of a complex of bimodules to itself are homotopic. -/
def AreHomotopic (M : GradedBimoduleComplex k wl wr) (f g : M.carrier →ₗ[k] M.carrier) : Prop :=
  ∃ h : M.carrier →ₗ[k] M.carrier, IsBimoduleMap M M 2 (-1) h ∧ f - g = M.d ∘ₗ h + h ∘ₗ M.d

theorem areHomotopic_refl (M : GradedBimoduleComplex k wl wr) (f : M.carrier →ₗ[k] M.carrier) :
    AreHomotopic M f f :=
  ⟨0, isBimoduleMap_of (IsBimodHom.zero M M _ _), by simp⟩

theorem isBimoduleMap_neg {M : GradedBimoduleComplex k wl wr} {p q : ℤ}
    {f : M.carrier →ₗ[k] M.carrier} (hf : IsBimoduleMap M M p q f) :
    IsBimoduleMap M M p q (-f) := by
  have := hf.isBimodHom.smul (-1)
  rw [neg_one_smul] at this
  exact isBimoduleMap_of this

theorem areHomotopic_tensor {σ : Type} {wm : σ → ℤ}
    {M : GradedBimoduleComplex k wl wm} {N : GradedBimoduleComplex k wm wr} {x : ι} {j : σ} {y : κ}
    (h₁ : AreHomotopic M (M.xl x) (M.xr j)) (h₂ : AreHomotopic N (N.xl j) (N.xr y)) :
    AreHomotopic (M.tensor N) ((M.tensor N).xl x) ((M.tensor N).xr y) := by
  obtain ⟨f, hf, hf'⟩ := h₁
  obtain ⟨g, hg, hg'⟩ := h₂
  have hF := (hf.isBimodHom.tensorMap (IsBimodHom.id N)).congr_deg (add_zero 2) (add_zero (-1))
  have hG := ((IsBimodHom.sign M).tensorMap hg.isBimodHom).congr_deg (zero_add 2) (zero_add (-1))
  refine ⟨_, isBimoduleMap_of (hF.add hG), tensor_ext _ _ fun m m' => ?_⟩
  have e₁ : M.xl x m = M.xr j m + (M.d (f m) + f (M.d m)) := by
    have := LinearMap.congr_fun hf' m
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at this
    rw [← this, add_sub_cancel]
  have e₂ : N.xr y m' = N.xl j m' - (N.d (g m') + g (N.d m')) := by
    have := LinearMap.congr_fun hg' m'
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at this
    rw [← this, sub_sub_cancel]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, tensor_xl_tmul,
    tensor_xr_tmul, tensor_d_tmul, tensorMap_tmul, map_add, LinearMap.id_apply, e₁, e₂, sign_sign,
    sign_d, hf.isBimodHom.sign_apply_neg_one, GradedBimoduleComplex.add_tmul,
    GradedBimoduleComplex.tmul_sub, GradedBimoduleComplex.tmul_add, GradedBimoduleComplex.neg_tmul,
    xr_tmul]
  abel

/-- If two complexes vanish in the homological degrees with `P`, so does their tensor product,
provided that one summand of a degree with `P` has `P`. -/
theorem tensor_piece_eq_bot {σ : Type} {wm : σ → ℤ} (M : GradedBimoduleComplex k wl wm)
    (N : GradedBimoduleComplex k wm wr) {P : ℤ → Prop} (hP : ∀ b q, P b → P q ∨ P (b - q))
    (hM : ∀ a b, P b → M.piece a b = ⊥) (hN : ∀ a b, P b → N.piece a b = ⊥) {a b : ℤ}
    (hb : P b) : (M.tensor N).piece a b = ⊥ := by
  refine eq_bot_iff.mpr (tensor_piece_le M N fun p q m m' hm hm' => ?_)
  rcases hP b q hb with hq | hq
  · rw [hM p q hq, Submodule.mem_bot] at hm
    rw [hm, zero_tmul]
    exact zero_mem _
  · rw [hN _ _ hq, Submodule.mem_bot] at hm'
    rw [hm', tmul_zero]
    exact zero_mem _

section Recolour

variable {n : ℕ} {ν ν' : Fin n → ℕ}

/-- The same complex, the colours on the right being given by an equal family. -/
def recolour (h : ν = ν') (M : GradedBimoduleComplex k wl (colourWeight ν)) :
    GradedBimoduleComplex k wl (colourWeight ν') :=
  h ▸ M

theorem recolour_tensor {κ : Type} {wm : κ → ℤ} (h : ν = ν')
    (L : GradedBimoduleComplex k wl wm) (M : GradedBimoduleComplex k wm (colourWeight ν)) :
    recolour h (L.tensor M) = L.tensor (recolour h M) := by
  subst h
  rfl

end Recolour

end Soergel.BraidComplexSanity
