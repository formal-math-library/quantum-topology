import Canon.RepresentationTheory.GeometricLanglands.Betti.Verlinde
import Canon.RepresentationTheory.GeometricLanglands.Betti.Verlinde.Sanity
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Betti.Verlinde

section Supports

universe w v u

variable (Γ : Type u) [Group Γ] [TopologicalSpace Γ]

set_option linter.checkUnivs false in
/-- Coherent sheaves on `Loc_Ǧ(T²)` with their set-theoretic support on `ℂ`-points (`Γ = Ǧ(ℂ)`):
a preadditive category with a zero object and a support map, closed, conjugation-stable,
isomorphism-invariant, and empty exactly on the zero sheaves.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose. -/
structure CoherentSheavesWithSupport where
  /-- The category `Coh(Loc_Ǧ(T²))`. -/
  Coh : Type w
  /-- `Coh` is a category. -/
  [category : Category.{v} Coh]
  /-- `Coh` is preadditive (the source's `Coh` is a dg category). -/
  [preadditive : Preadditive Coh]
  /-- `Coh` has a zero object, the zero sheaf. -/
  [hasZeroObject : HasZeroObject Coh]
  /-- The support of a coherent sheaf. -/
  supp : Coh → Set (commutingPairs Γ)
  /-- Supports are closed. -/
  isClosed_supp (F : Coh) : IsClosed (supp F)
  /-- Supports are stable under conjugation. -/
  smul_mem_supp (F : Coh) (g : ConjAct Γ) {z : commutingPairs Γ} : z ∈ supp F → g • z ∈ supp F
  /-- Isomorphic sheaves have the same support. -/
  supp_eq_of_iso {F F' : Coh} : (F ≅ F') → supp F = supp F'
  /-- A sheaf has empty support exactly when it is zero. -/
  supp_eq_empty_iff (F : Coh) : supp F = ∅ ↔ IsZero F

attribute [instance] CoherentSheavesWithSupport.category CoherentSheavesWithSupport.preadditive
  CoherentSheavesWithSupport.hasZeroObject

/-- For a pretriangulated `Coh(Loc_Ǧ(T²))`, the support laws of the triangulated structure: shifts
do not change supports, and the support of the middle term of a distinguished triangle lies in the
union of the supports of the outer terms.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose. -/
class CoherentSheavesWithSupport.IsTriangulated (S : CoherentSheavesWithSupport.{w, v} Γ)
    [HasShift S.Coh ℤ] [∀ n : ℤ, (shiftFunctor S.Coh n).Additive] [Pretriangulated S.Coh] :
    Prop where
  /-- A shifted sheaf has the same support. -/
  supp_shift (F : S.Coh) (n : ℤ) : S.supp ((shiftFunctor S.Coh n).obj F) = S.supp F
  /-- The support of an extension lies in the union of the supports of its outer terms. -/
  supp_obj₂_subset (T : Triangle S.Coh) (hT : T ∈ distTriang S.Coh) :
    S.supp T.obj₂ ⊆ S.supp T.obj₁ ∪ S.supp T.obj₃

/-- The full subcategory of coherent sheaves whose support is proper over `Loc_Ǧ(S¹) = Ǧ/Ǧ` under
restriction to the second loop.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose. -/
def coherentVerlinde (S : CoherentSheavesWithSupport.{w, v} Γ) : ObjectProperty S.Coh :=
  fun F => IsProperOverSecondLoop Γ (S.supp F)

end Supports

/-- The coordinate ring `ℂ[ℤ²]` of `𝔾ₘ²`. -/
abbrev LocGmRing : Type := MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ)

/-- The character `(m, n) ↦ aᵐ bⁿ` of `ℤ²` at a point `(a, b)` of `(ℂˣ)²`. -/
def locGmCharacter (z : ℂˣ × ℂˣ) : Multiplicative ℤ × Multiplicative ℤ →* ℂ :=
  (Units.coeHom ℂ).comp ((zpowersHom ℂˣ z.1).coprod (zpowersHom ℂˣ z.2))

/-- Evaluation of a Laurent polynomial `f ∈ ℂ[ℤ²]` at a point `(a, b)` of `(ℂˣ)²`. -/
def locGmEval (z : ℂˣ × ℂˣ) : LocGmRing →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ _ (locGmCharacter z)

/-- Evaluation of a fixed Laurent polynomial is continuous in the point (analytic topology). -/
theorem continuous_locGmEval (f : LocGmRing) : Continuous fun z : ℂˣ × ℂˣ => locGmEval z f := by
  simp only [locGmEval, MonoidAlgebra.lift_apply, Finsupp.sum]
  refine continuous_finsetSum _ fun g _ => (continuous_const (y := f.coeff g)).smul ?_
  simp only [locGmCharacter, MonoidHom.comp_apply, MonoidHom.coprod_apply, zpowersHom_apply,
    Units.coeHom_apply]
  exact Units.continuous_val.comp
    (((continuous_zpow _).comp continuous_fst).mul ((continuous_zpow _).comp continuous_snd))

/-- Every character of `ℤ²` is the character at a point of `(ℂˣ)²`. -/
theorem exists_locGmCharacter_eq (χ : Multiplicative ℤ × Multiplicative ℤ →* ℂ) :
    ∃ z : ℂˣ × ℂˣ, locGmCharacter z = χ := by
  refine ⟨((zpowersHom ℂˣ).symm (χ.toHomUnits.comp (MonoidHom.inl _ _)),
    (zpowersHom ℂˣ).symm (χ.toHomUnits.comp (MonoidHom.inr _ _))), ?_⟩
  show (Units.coeHom ℂ).comp
    ((zpowersHom ℂˣ ((zpowersHom ℂˣ).symm (χ.toHomUnits.comp (MonoidHom.inl _ _)))).coprod
      (zpowersHom ℂˣ ((zpowersHom ℂˣ).symm (χ.toHomUnits.comp (MonoidHom.inr _ _))))) = χ
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, MonoidHom.coprod_unique]
  exact MonoidHom.ext fun _ => rfl

/-- A subalgebra containing the images of `1` and `-1` contains the image of `ℤ`. -/
theorem map_mem_of_generators {A : Subalgebra ℂ LocGmRing} (θ : Multiplicative ℤ →* LocGmRing)
    (h₁ : θ (Multiplicative.ofAdd 1) ∈ A) (h₂ : θ (Multiplicative.ofAdd (-1)) ∈ A)
    (m : Multiplicative ℤ) : θ m ∈ A := by
  have key : ∀ k : ℤ, θ (Multiplicative.ofAdd k) ∈ A := by
    intro k
    refine Int.induction_on k ?_ (fun i hi => ?_) (fun i hi => ?_)
    · rw [ofAdd_zero, map_one]
      exact A.one_mem
    · rw [ofAdd_add, map_mul]
      exact A.mul_mem hi h₁
    · rw [sub_eq_add_neg, ofAdd_add, map_mul]
      exact A.mul_mem hi h₂
  exact key (Multiplicative.toAdd m)

/-- `ℂ[ℤ²]` is a quotient of a polynomial ring in four variables. -/
theorem exists_mvPolynomial_surjective :
    ∃ p : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] LocGmRing, Function.Surjective p := by
  let θ₁ : Multiplicative ℤ →* LocGmRing :=
    (MonoidAlgebra.of ℂ (Multiplicative ℤ × Multiplicative ℤ)).comp (MonoidHom.inl _ _)
  let θ₂ : Multiplicative ℤ →* LocGmRing :=
    (MonoidAlgebra.of ℂ (Multiplicative ℤ × Multiplicative ℤ)).comp (MonoidHom.inr _ _)
  let x : Fin 4 → LocGmRing := ![θ₁ (Multiplicative.ofAdd 1), θ₁ (Multiplicative.ofAdd (-1)),
    θ₂ (Multiplicative.ofAdd 1), θ₂ (Multiplicative.ofAdd (-1))]
  have hx (i : Fin 4) : x i ∈ (MvPolynomial.aeval (R := ℂ) x).range :=
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X i, MvPolynomial.aeval_X x i⟩
  refine ⟨MvPolynomial.aeval x, fun f => (AlgHom.mem_range _).1 ?_⟩
  refine MonoidAlgebra.induction_on f (fun g => ?_) (fun a b ha hb => ?_) (fun r a ha => ?_)
  · obtain ⟨m, n⟩ := g
    have hg : MonoidAlgebra.of ℂ (Multiplicative ℤ × Multiplicative ℤ) (m, n) = θ₁ m * θ₂ n := by
      show _ = MonoidAlgebra.of ℂ (Multiplicative ℤ × Multiplicative ℤ) (m, 1) *
        MonoidAlgebra.of ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, n)
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    rw [hg]
    exact Subalgebra.mul_mem _ (map_mem_of_generators θ₁ (hx 0) (hx 1) m)
      (map_mem_of_generators θ₂ (hx 2) (hx 3) n)
  · exact Subalgebra.add_mem _ ha hb
  · exact Subalgebra.smul_mem _ ha r

/-- The kernel of a surjection from `ℂ[ℤ²]` to a field vanishes at a point of `(ℂˣ)²`. -/
theorem exists_locGmEval_of_surjective {K : Type} [Field K] [Algebra ℂ K]
    (φ : LocGmRing →ₐ[ℂ] K) (hφ : Function.Surjective φ) :
    ∃ z : ℂˣ × ℂˣ, ∀ f, φ f = 0 → locGmEval z f = 0 := by
  obtain ⟨p, hp⟩ := exists_mvPolynomial_surjective
  have hs := hφ.comp hp
  have hint := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
    (φ.comp p).toRingHom hs
  have hC : (φ.comp p).toRingHom.comp MvPolynomial.C = algebraMap ℂ K :=
    RingHom.ext fun c => (φ.comp p).commutes c
  rw [hC] at hint
  haveI : Algebra.IsIntegral ℂ K := ⟨fun y => hint y⟩
  have ψ : K →ₐ[ℂ] ℂ := IsAlgClosed.lift
  obtain ⟨z, hz⟩ := exists_locGmCharacter_eq
    ((MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ × Multiplicative ℤ)).symm (ψ.comp φ))
  refine ⟨z, fun f hf => ?_⟩
  have h : locGmEval z = ψ.comp φ := by
    rw [locGmEval, hz, Equiv.apply_symm_apply]
  rw [h, AlgHom.comp_apply, hf, map_zero]

/-- The Nullstellensatz for `ℂ[ℤ²]`: a proper ideal vanishes at some point of `(ℂˣ)²`. -/
theorem exists_locGmEval_eq_zero {I : Ideal LocGmRing} (hI : I ≠ ⊤) :
    ∃ z : ℂˣ × ℂˣ, ∀ f ∈ I, locGmEval z f = 0 := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : Field (LocGmRing ⧸ M) := Ideal.Quotient.field M
  obtain ⟨z, hz⟩ := exists_locGmEval_of_surjective (K := LocGmRing ⧸ M)
    (Ideal.Quotient.mkₐ ℂ M) (Ideal.Quotient.mkₐ_surjective _ _)
  refine ⟨z, fun f hf => ?_⟩
  have h0 : Ideal.Quotient.mk M f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hIM hf)
  exact hz f h0

/-- The homotopy category `K(ℂ[ℤ²])` of complexes of modules over the coordinate ring of `𝔾ₘ²`. -/
abbrev LocGmHomotopy : Type 1 :=
  HomotopyCategory (ModuleCat.{0} LocGmRing) (ComplexShape.up ℤ)

/-- The annihilator `{f | f • 𝟙_K = 0}` of a complex `K` under the central `ℂ[ℤ²]`-action. -/
def homotopyAnnihilator (K : LocGmHomotopy) : Ideal LocGmRing where
  carrier := {f | f • 𝟙 K = 0}
  zero_mem' := zero_smul _ _
  add_mem' {f g} hf hg := by
    show (f + g) • 𝟙 K = 0
    rw [add_smul, show f • 𝟙 K = 0 from hf, show g • 𝟙 K = 0 from hg, add_zero]
  smul_mem' c f hf := by
    show (c * f) • 𝟙 K = 0
    rw [mul_smul, show f • 𝟙 K = 0 from hf, smul_zero]

theorem mem_homotopyAnnihilator {K : LocGmHomotopy} {f : LocGmRing} :
    f ∈ homotopyAnnihilator K ↔ f • 𝟙 K = 0 :=
  Iff.rfl

/-- An element annihilating `K` kills every morphism out of `K`. -/
theorem smul_eq_zero_of_mem_homotopyAnnihilator {K L : LocGmHomotopy} {f : LocGmRing}
    (hf : f ∈ homotopyAnnihilator K) (φ : K ⟶ L) : f • φ = 0 := by
  rw [← Category.id_comp φ, ← Linear.smul_comp, mem_homotopyAnnihilator.1 hf, zero_comp]

theorem homotopyAnnihilator_eq_of_iso {K K' : LocGmHomotopy} (e : K ≅ K') :
    homotopyAnnihilator K = homotopyAnnihilator K' := by
  have key : ∀ {K K' : LocGmHomotopy} (e : K ≅ K'),
      homotopyAnnihilator K ≤ homotopyAnnihilator K' := fun {K K'} e f hf => by
    rw [mem_homotopyAnnihilator, ← e.inv_hom_id, ← Linear.comp_smul,
      smul_eq_zero_of_mem_homotopyAnnihilator hf, comp_zero]
  exact le_antisymm (key e) (key e.symm)

theorem homotopyAnnihilator_eq_top_iff (K : LocGmHomotopy) :
    homotopyAnnihilator K = ⊤ ↔ IsZero K := by
  rw [Ideal.eq_top_iff_one, mem_homotopyAnnihilator, one_smul]
  exact ⟨fun h => (IsZero.iff_id_eq_zero K).2 h, fun h => h.eq_of_src _ _⟩

/-- The support of a complex on `ℂ`-points: the commuting pairs `(a, b)` at which every element
of its annihilator vanishes. -/
def homotopySupport (K : LocGmHomotopy) : Set (commutingPairs ℂˣ) :=
  {z | ∀ f ∈ homotopyAnnihilator K, locGmEval z.1 f = 0}

theorem isClosed_homotopySupport (K : LocGmHomotopy) : IsClosed (homotopySupport K) := by
  have : homotopySupport K = ⋂ f ∈ homotopyAnnihilator K, {z | locGmEval z.1 f = 0} := by
    ext z; simp [homotopySupport]
  rw [this]
  exact isClosed_biInter fun f _ =>
    isClosed_eq ((continuous_locGmEval f).comp continuous_subtype_val) continuous_const

/-- The support is empty exactly on the zero complexes (the Nullstellensatz for `ℂ[ℤ²]`). -/
theorem homotopySupport_eq_empty_iff (K : LocGmHomotopy) :
    homotopySupport K = ∅ ↔ IsZero K := by
  rw [← homotopyAnnihilator_eq_top_iff]
  constructor
  · intro h
    by_contra hI
    obtain ⟨z, hz⟩ := exists_locGmEval_eq_zero hI
    have hmem : (⟨z, Commute.all _ _⟩ : commutingPairs ℂˣ) ∈ homotopySupport K := hz
    rw [h] at hmem
    exact hmem
  · intro h
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    have h1 := hz 1 (h ▸ Submodule.mem_top)
    rw [map_one] at h1
    exact one_ne_zero h1

/-- `Coh(Loc_{𝔾ₘ}(T²))` as the pretriangulated homotopy category `K(ℂ[ℤ²])`, with supports on
`(ℂˣ)²` (`Ǧ = 𝔾ₘ`, `Ǧ(ℂ) = ℂˣ` with the analytic topology) the zero loci of the annihilators of
the identities.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose (pdf p. 16), at `Ǧ = 𝔾ₘ`.
Catalogue: rt-def-coherent-verlinde-category. -/
def locGmHomotopySheaves : CoherentSheavesWithSupport.{1, 0, 0} ℂˣ where
  Coh := LocGmHomotopy
  supp := homotopySupport
  isClosed_supp := isClosed_homotopySupport
  smul_mem_supp K g z hz := by
    have h : g • z = z := Subtype.ext (Prod.ext
      (show g • z.1.1 = z.1.1 by rw [ConjAct.smul_def, mul_comm, inv_mul_cancel_left])
      (show g • z.1.2 = z.1.2 by rw [ConjAct.smul_def, mul_comm, inv_mul_cancel_left]))
    rw [h]
    exact hz
  supp_eq_of_iso e := by
    show homotopySupport _ = homotopySupport _
    unfold homotopySupport
    rw [homotopyAnnihilator_eq_of_iso e]
  supp_eq_empty_iff := homotopySupport_eq_empty_iff

/-- The support of the middle term of a distinguished triangle of `K(ℂ[ℤ²])` lies in the union of
the supports of its outer terms: if `f₁` annihilates `K₁` and `f₃` annihilates `K₃`, then `f₁ f₃`
annihilates `K₂`. -/
theorem homotopySupport_obj₂_subset (T : Triangle LocGmHomotopy)
    (hT : T ∈ distTriang LocGmHomotopy) :
    homotopySupport T.obj₂ ⊆ homotopySupport T.obj₁ ∪ homotopySupport T.obj₃ := by
  intro z hz
  by_contra h
  simp only [Set.mem_union, not_or, homotopySupport, Set.mem_ofPred_eq, not_forall] at h
  obtain ⟨⟨f₁, hf₁, e₁⟩, ⟨f₃, hf₃, e₃⟩⟩ := h
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ T hT (f₃ • 𝟙 T.obj₂) (by
    rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id T.mor₂, ← Linear.comp_smul,
      mem_homotopyAnnihilator.1 hf₃, comp_zero])
  have hmem : f₁ * f₃ ∈ homotopyAnnihilator T.obj₂ := by
    rw [mem_homotopyAnnihilator, mul_smul, ha, ← Linear.comp_smul,
      smul_eq_zero_of_mem_homotopyAnnihilator hf₁, comp_zero]
  have := hz _ hmem
  rw [map_mul] at this
  exact mul_ne_zero e₁ e₃ this

/-- Shifting does not change the annihilator: the shift functor of `K(ℂ[ℤ²])` is `ℂ[ℤ²]`-linear
and faithful. -/
theorem homotopyAnnihilator_shift (K : LocGmHomotopy) (n : ℤ) :
    homotopyAnnihilator ((shiftFunctor LocGmHomotopy n).obj K) = homotopyAnnihilator K := by
  ext f
  rw [mem_homotopyAnnihilator, mem_homotopyAnnihilator]
  have h : f • 𝟙 ((shiftFunctor LocGmHomotopy n).obj K) =
      (shiftFunctor LocGmHomotopy n).map (f • 𝟙 K) := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [h]
  constructor
  · intro h0
    apply (shiftFunctor LocGmHomotopy n).map_injective
    rw [h0, Functor.map_zero]
  · intro h0
    rw [h0, Functor.map_zero]

/-- Shifting does not change the support. -/
theorem homotopySupport_shift (K : LocGmHomotopy) (n : ℤ) :
    homotopySupport ((shiftFunctor LocGmHomotopy n).obj K) = homotopySupport K := by
  unfold homotopySupport
  rw [homotopyAnnihilator_shift]

instance : HasShift locGmHomotopySheaves.Coh ℤ :=
  inferInstanceAs (HasShift LocGmHomotopy ℤ)

instance (n : ℤ) : (shiftFunctor locGmHomotopySheaves.Coh n).Additive :=
  inferInstanceAs (shiftFunctor LocGmHomotopy n).Additive

instance : Pretriangulated locGmHomotopySheaves.Coh :=
  inferInstanceAs (Pretriangulated LocGmHomotopy)

/-- The support laws for `K(ℂ[ℤ²])` at `Ǧ = 𝔾ₘ`: shifting keeps the annihilator, and if `f₁`
annihilates `K₁` and `f₃` annihilates `K₃` in a distinguished triangle, then `f₁ f₃` annihilates
`K₂`.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2, prose (pdf p. 16), at `Ǧ = 𝔾ₘ`.
Catalogue: rt-def-coherent-verlinde-category. -/
instance locGmHomotopySheaves_isTriangulated :
    CoherentSheavesWithSupport.IsTriangulated ℂˣ locGmHomotopySheaves where
  supp_shift K n := homotopySupport_shift K n
  supp_obj₂_subset T hT := homotopySupport_obj₂_subset T hT

/-- The structure sheaf of `𝔾ₘ²`: the complex `ℂ[ℤ²]` concentrated in degree `0`. -/
def locGmStructureComplex : LocGmHomotopy :=
  (HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single (ModuleCat.{0} LocGmRing) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of LocGmRing LocGmRing))

/-- Only `0` annihilates the structure complex. -/
theorem homotopyAnnihilator_locGmStructureComplex :
    homotopyAnnihilator locGmStructureComplex = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  let X := (HomologicalComplex.single (ModuleCat.{0} LocGmRing) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of LocGmRing LocGmRing)
  have hq : (HomotopyCategory.quotient _ _).map (f • 𝟙 X) =
      (HomotopyCategory.quotient _ _).map 0 := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact mem_homotopyAnnihilator.1 hf
  have h := (HomotopyCategory.homotopyOfEq _ _ hq).comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
    HomologicalComplex.single_obj_d, HomologicalComplex.single_obj_d, zero_comp, comp_zero,
    zero_add, zero_add, HomologicalComplex.zero_f, HomologicalComplex.smul_f_apply,
    HomologicalComplex.id_f] at h
  have h' : f • 𝟙 (ModuleCat.of LocGmRing LocGmRing) = 0 := by
    have e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of LocGmRing LocGmRing)
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← Linear.comp_smul, ← Linear.smul_comp, h,
      zero_comp, comp_zero]
  simpa using congrArg (fun φ => φ.hom (1 : LocGmRing)) h'

/-- Nondegeneracy: the structure complex is supported on all of `(ℂˣ)²`. -/
theorem homotopySupport_locGmStructureComplex :
    locGmHomotopySheaves.supp locGmStructureComplex = Set.univ := by
  refine Set.eq_univ_of_forall fun z f hf => ?_
  change f ∈ homotopyAnnihilator locGmStructureComplex at hf
  rw [homotopyAnnihilator_locGmStructureComplex, Submodule.mem_bot] at hf
  rw [hf, map_zero]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Betti.Verlinde
