import Canon.RingTheory.AdicCompletion.AssociatedGraded
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.DivMod

noncomputable section

open CategoryTheory Limits Polynomial AlgebraicTopology

universe u v

namespace Ideal.AssociatedGradedRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Every element of `I·R[It]` has degree-`n` coefficient in `Iⁿ⁺¹`. -/
theorem coeff_mem_pow_succ_of_mem (I : Ideal R) {p : reesAlgebra I}
    (hp : p ∈ I.map (algebraMap R (reesAlgebra I))) (n : ℕ) :
    (p : R[X]).coeff n ∈ I ^ (n + 1) := by
  have hp' : p ∈ Submodule.span (reesAlgebra I) (algebraMap R (reesAlgebra I) '' I) := hp
  clear hp
  induction hp' using Submodule.span_induction generalizing n with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    show (C r : R[X]).coeff n ∈ _
    rcases n with _ | n
    · rw [coeff_C_zero, zero_add, pow_one]; exact hr
    · rw [coeff_C_succ]; exact zero_mem _
  | zero => show (0 : R[X]).coeff n ∈ _; rw [coeff_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    show ((x : R[X]) + y).coeff n ∈ _
    rw [coeff_add]
    exact add_mem (hx n) (hy n)
  | smul a x _ hx =>
    show ((a : R[X]) * x).coeff n ∈ _
    rw [coeff_mul]
    refine sum_mem _ fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    have h := mul_mem_mul ((mem_reesAlgebra_iff I _).1 a.2 ij.1) (hx ij.2)
    rwa [← pow_add, show ij.1 + (ij.2 + 1) = n + 1 by omega] at h

/-- The degree-one element `2t` of the Rees algebra `ℤ[(2)t]`. -/
def twoT : reesAlgebra (Ideal.span {(2 : ℤ)}) :=
  ⟨monomial 1 2, reesAlgebra.monomial_mem.2 (by
    rw [pow_one]; exact subset_span (Set.mem_singleton _))⟩

/-- In `gr_{(2)}(ℤ) = 𝔽₂[t]` the element `2` vanishes: degree `0` is `ℤ/(2)`, not `ℤ` or `ℤ/(4)`. -/
theorem two_eq_zero : (2 : (Ideal.span {(2 : ℤ)}).AssociatedGradedRing) = 0 := by
  rw [← map_ofNat (Ideal.Quotient.mk ((Ideal.span {(2 : ℤ)}).map
      (algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)}))))) 2, Ideal.Quotient.eq_zero_iff_mem,
    ← map_ofNat (algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)}))) 2]
  exact mem_map_of_mem _ (subset_span (Set.mem_singleton _))

/-- In `gr_{(2)}(ℤ) = 𝔽₂[t]` the degree-one class of `2t` is not nilpotent: `(2t)ᵏ = 2ᵏtᵏ` and
`2ᵏ ∉ (2)ᵏ⁺¹`. -/
theorem not_isNilpotent_twoT :
    ¬ IsNilpotent (Ideal.Quotient.mk ((Ideal.span {(2 : ℤ)}).map
      (algebraMap ℤ (reesAlgebra (Ideal.span {(2 : ℤ)})))) twoT) := by
  rintro ⟨k, hk⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
  have h := coeff_mem_pow_succ_of_mem _ hk k
  simp only [SubmonoidClass.coe_pow, twoT, monomial_pow, one_mul, coeff_monomial, ↓reduceIte,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have h0 : (0 : ℤ) < 2 ^ k := pow_pos (by norm_num) k
  have h1 := Int.le_of_dvd h0 h
  rw [pow_succ] at h1
  linarith

/-- Functoriality: the identity of `R` induces the identity of `gr_I(R)`. -/
theorem map_id (I : Ideal R) :
    AssociatedGradedRing.map (I := I) (J := I) (RingHom.id R) (fun _ h => h) =
      RingHom.id I.AssociatedGradedRing := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply, RingHom.id_apply, AssociatedGradedRing.map, Ideal.quotientMap_mk]
  congr 1
  exact Subtype.ext (by simp only [mapRingHom_id, RingHom.coe_restrict_apply, RingHom.id_apply])

/-- Functoriality: `gr` of a composite is the composite of the `gr` maps. -/
theorem map_comp {I : Ideal R} {J : Ideal S} {K : Ideal T} (f : R →+* S) (g : S →+* T)
    (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    AssociatedGradedRing.map (g.comp f) (fun _ hx => hg (hf hx)) =
      (AssociatedGradedRing.map g hg).comp (AssociatedGradedRing.map f hf) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply, AssociatedGradedRing.map, Ideal.quotientMap_mk]
  congr 1
  exact Subtype.ext (by
    simp only [RingHom.coe_restrict_apply, coe_mapRingHom, Polynomial.map_map])

/-- Degenerate case `I = ⊤`: `gr_R(R)` is the zero ring. -/
theorem subsingleton_top : Subsingleton (⊤ : Ideal R).AssociatedGradedRing := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one (algebraMap R (⊤ : Ideal R).AssociatedGradedRing),
    ← Ideal.Quotient.mk_algebraMap, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_map_of_mem _ Submodule.mem_top

/-- Degenerate case `I = ⊥`: `gr_⊥(R) = R`, concentrated in degree `0`. -/
theorem bijective_algebraMap_bot :
    Function.Bijective (algebraMap R (⊥ : Ideal R).AssociatedGradedRing) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] at hab
    have h0 := coeff_mem_pow_succ_of_mem _ hab 0
    rw [zero_add, pow_one, Ideal.mem_bot] at h0
    simp only [AddSubgroupClass.coe_sub, SubalgebraClass.coe_algebraMap, algebraMap_eq, coeff_sub,
      coeff_C_zero] at h0
    exact sub_eq_zero.1 h0
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨(p : R[X]).coeff 0, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
    refine Subtype.ext (Polynomial.ext fun i => ?_)
    rw [Subalgebra.coe_algebraMap, algebraMap_eq]
    rcases i with _ | i
    · rw [coeff_C_zero]
    · have h := (mem_reesAlgebra_iff ⊥ _).1 p.2 (i + 1)
      rw [pow_succ, Ideal.mul_bot, Ideal.mem_bot] at h
      rw [coeff_C_succ, h]

/-- The class of `a tⁿ` vanishes when `a ∈ Iⁿ⁺¹ = Iⁿ · I`. -/
theorem mk_eq_zero_of_mem (I : Ideal R) (n : ℕ) (a : ↥(I ^ n)) (ha : (a : R) ∈ I ^ (n + 1)) :
    mk I n a = 0 := by
  obtain ⟨a, ha'⟩ := a
  suffices a ∈ I ^ n ∧ ∀ h : monomial n a ∈ reesAlgebra I,
      (⟨monomial n a, h⟩ : reesAlgebra I) ∈ I.map (algebraMap R (reesAlgebra I)) from
    Ideal.Quotient.eq_zero_iff_mem.2 (this.2 _)
  replace ha : a ∈ I ^ n * I := by rw [← pow_succ]; exact ha
  clear ha'
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy =>
    refine ⟨mul_mem_right _ _ hx, fun _ => ?_⟩
    convert mul_mem_right (⟨monomial n x, reesAlgebra.monomial_mem.2 hx⟩ : reesAlgebra I) _
      (mem_map_of_mem (algebraMap R (reesAlgebra I)) hy) using 1
    exact Subtype.ext (by
      show monomial n (x * y) = _
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_eq, C_mul_monomial,
        mul_comm y x])
  | add x _ y _ hx hy =>
    refine ⟨add_mem hx.1 hy.1, fun _ => ?_⟩
    convert add_mem (hx.2 (reesAlgebra.monomial_mem.2 hx.1))
      (hy.2 (reesAlgebra.monomial_mem.2 hy.1)) using 1
    exact Subtype.ext (by rw [AddMemClass.coe_add, ← map_add])

/-- Characterisation (degree `n`): the class of `a tⁿ` (`a ∈ Iⁿ`) is zero iff `a ∈ Iⁿ⁺¹`, so
`gradedPiece I n ≅ Iⁿ/Iⁿ⁺¹`. -/
theorem mk_eq_zero_iff (I : Ideal R) (n : ℕ) (a : ↥(I ^ n)) :
    mk I n a = 0 ↔ (a : R) ∈ I ^ (n + 1) := by
  refine ⟨fun h => ?_, mk_eq_zero_of_mem I n a⟩
  have h' := coeff_mem_pow_succ_of_mem I (Ideal.Quotient.eq_zero_iff_mem.1 h) n
  change (monomial n (a : R)).coeff n ∈ _ at h'
  rwa [coeff_monomial_same] at h'

/-- Characterisation: the induced map is graded, `map f h` sends `gradedPiece I n` into
`gradedPiece J n` (here with `R` and `S` in independent universes). -/
theorem map_mem_gradedPiece {S' : Type v} [CommRing S'] {I : Ideal R} {J : Ideal S'}
    (f : R →+* S') (h : I ≤ J.comap f) (n : ℕ) {x : I.AssociatedGradedRing}
    (hx : x ∈ gradedPiece I n) : AssociatedGradedRing.map f h x ∈ gradedPiece J n := by
  obtain ⟨a, rfl⟩ := hx
  have ha : f a ∈ J ^ n := by
    have h' := mem_map_of_mem f a.2
    rw [Ideal.map_pow] at h'
    exact Ideal.pow_right_mono (map_le_iff_le_comap.2 h) n h'
  refine ⟨⟨f a, ha⟩, ?_⟩
  show Ideal.Quotient.mk _ _ = AssociatedGradedRing.map f h (Ideal.Quotient.mk _ _)
  rw [AssociatedGradedRing.map, Ideal.quotientMap_mk]
  congr 1
  exact Subtype.ext (by
    show monomial n (f a) = Polynomial.map f (monomial n (a : R))
    rw [Polynomial.map_monomial])

end Ideal.AssociatedGradedRing

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- Degenerate case `I = ⊤` (`V(I) = ∅`): every level of the formal completion is empty. -/
theorem formalCompletion_top_isEmpty (G : Over (Spec (CommRingCat.of R))) (n : ℕ) :
    IsEmpty ((formalCompletion (⊤ : Ideal R) G).obj n).left := by
  simp only [formalCompletion, Functor.ofSequence_obj, Over.pullback_obj_left, Over.mk_hom]
  have : Subsingleton (R ⧸ (⊤ : Ideal R) ^ (n + 1)) :=
    Ideal.Quotient.subsingleton_iff.2 (by simp)
  have e : IsEmpty (PrimeSpectrum (R ⧸ (⊤ : Ideal R) ^ (n + 1))) := inferInstance
  exact ⟨fun x => e.false (pullback.fst (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk ((⊤ : Ideal R) ^ (n + 1))))) G.hom x)⟩

/-- Degenerate case `I = ⊥` (`V(I) = X`): every level of the formal completion is all of `G`. -/
theorem formalCompletion_bot_isIso (G : Over (Spec (CommRingCat.of R))) (n : ℕ) :
    IsIso ((formalCompletion (⊥ : Ideal R) G).obj n).hom := by
  have hb : Function.Bijective (Ideal.Quotient.mk ((⊥ : Ideal R) ^ (n + 1))) := by
    refine ⟨fun a b hab => ?_, Ideal.Quotient.mk_surjective⟩
    rw [Ideal.Quotient.eq, pow_succ, Ideal.mul_bot, Ideal.mem_bot, sub_eq_zero] at hab
    exact hab
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk ((⊥ : Ideal R) ^ (n + 1)))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have hs : IsIso (pullback.snd (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk ((⊥ : Ideal R) ^ (n + 1))))) G.hom) := inferInstance
  exact hs

/-- Level one of the `(2)`-adic formal completion of `Spec ℤ` is `Spec (ℤ/4)`, which is not
reduced: the levels are infinitesimal thickenings, not the closed fibre. -/
theorem formalCompletion_two_one_not_isReduced :
    ¬ IsReduced ((formalCompletion (Ideal.span {(2 : ℤ)})
      (Over.mk (𝟙 (Spec (CommRingCat.of ℤ))))).obj 1).left := by
  simp only [formalCompletion, Functor.ofSequence_obj, Over.pullback_obj_left, Over.mk_hom]
  intro h
  have hR : IsReduced (Spec (CommRingCat.of (ℤ ⧸ Ideal.span {(2 : ℤ)} ^ 2))) :=
    isReduced_of_isOpenImmersion (inv (pullback.fst (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ 2)))) (𝟙 _)))
  rw [affine_isReduced_iff] at hR
  have h4 : IsNilpotent (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)} ^ 2) 2) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  have h2 := hR.eq_zero _ h4
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  norm_num at h2

end AlgebraicGeometry

namespace AnimatedAlgebra

variable {A : Type u} [CommRing A]

/-- A map of `ℕ`-chain complexes of abelian groups with `d₁₀ = 0` on both sides which is
a quasi-isomorphism in degree `0` is bijective in degree `0`. -/
theorem bijective_f_zero_of_quasiIsoAt {K L : ChainComplex AddCommGrpCat.{u} ℕ} (φ : K ⟶ L)
    (hK : K.d 1 0 = 0) (hL : L.d 1 0 = 0) (hφ : QuasiIsoAt φ 0) :
    Function.Bijective (φ.f 0) := by
  have h := (quasiIsoAt_iff' φ 1 0 0 (by simp) (by simp)).1 hφ
  have hK0 : K.d 0 0 = 0 := K.shape _ _ (by simp)
  have hL0 : L.d 0 0 = 0 := L.shape _ _ (by simp)
  exact ⟨(AddCommGrpCat.mono_iff_injective _).1
      ((ShortComplex.quasiIso_iff_of_zeros
        ((HomologicalComplex.shortComplexFunctor' _ _ 1 0 0).map φ) hK hK0 hL).1 h).2,
    (AddCommGrpCat.epi_iff_surjective _).1
      ((ShortComplex.quasiIso_iff_of_zeros'
        ((HomologicalComplex.shortComplexFunctor' _ _ 1 0 0).map φ) hK0 hL hL0).1 h).2⟩

/-- The Moore complex of a constant simplicial algebra has `d₁₀ = δ₀ - δ₁ = 0`. -/
theorem const_d_one_zero (B : CommAlgCat.{u} A) :
    ((alternatingFaceMapComplex AddCommGrpCat.{u}).obj (((SimplicialObject.whiskering _ _).obj
      (forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u})).obj ((SimplicialObject.const _).obj B))).d 1 0
      = 0 := by
  show (AlternatingFaceMapComplex.obj _).d (0 + 1) 0 = 0
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp only [Nat.reduceAdd, AlternatingFaceMapComplex.obj_X, Int.reduceNeg, SimplicialObject.δ,
    SimplicialObject.whiskering_obj_obj_map, Functor.const_obj_obj, Functor.const_obj_map,
    Functor.comp_map, CommAlgCat.forget₂_commRingCat_obj, CommAlgCat.forget₂_commRingCat_map,
    CommAlgCat.hom_id, AlgHom.id_toRingHom, CommRingCat.ofHom_id, CategoryTheory.Functor.map_id,
    Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.mod_succ,
    pow_one]
  abel

/-- A map `f : B → C` of discrete `A`-algebras, as a map of constant simplicial
algebras, is a weak equivalence iff it is bijective (discrete algebras have `π₀ = B`). -/
theorem weakEquivalence_const_iff {B C : CommAlgCat.{u} A} (f : B ⟶ C) :
    weakEquivalence A ((SimplicialObject.const _).map f) ↔ Function.Bijective f := by
  constructor
  · intro hf
    have hq : QuasiIso _ := hf
    have hb := bijective_f_zero_of_quasiIsoAt _ (const_d_one_zero B) (const_d_one_zero C)
      (hq.quasiIsoAt 0)
    exact hb
  · intro hf
    have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 hf
    show QuasiIso _
    infer_instance

/-- Non-instance: the quotient map `ℤ → ℤ/2` of discrete `ℤ`-algebras is not a weak
equivalence. -/
theorem not_weakEquivalence_const_int_zmod_two :
    ¬ weakEquivalence ℤ ((SimplicialObject.const _).map
      (CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2)) :
        CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ (ZMod 2))) := by
  rw [weakEquivalence_const_iff]
  intro h
  change Function.Bijective (Algebra.ofId ℤ (ZMod 2)) at h
  have h2 : (2 : ℤ) = 0 := h.1 (show Algebra.ofId ℤ (ZMod 2) 2 = Algebra.ofId ℤ (ZMod 2) 0 by
    rw [map_ofNat, map_zero]; decide)
  exact two_ne_zero h2

/-- Discrete algebras stay distinct in the homotopy category: if a localization functor
to `HomotopyCategory A` inverts the map of constant simplicial algebras on `f`, then `f` is
bijective. -/
theorem bijective_of_isIso_map_const
    (L : SimplicialObject (CommAlgCat.{u} A) ⥤ HomotopyCategory A)
    [L.IsLocalization (weakEquivalence A)] {B C : CommAlgCat.{u} A} (f : B ⟶ C)
    (h : IsIso (L.map ((SimplicialObject.const _).map f))) : Function.Bijective f := by
  let F : CommAlgCat.{u} A ⥤ AddCommGrpCat.{u} := forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙
    forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let H : SimplicialObject (CommAlgCat.{u} A) ⥤ AddCommGrpCat.{u} :=
    (SimplicialObject.whiskering _ _).obj F ⋙ alternatingFaceMapComplex AddCommGrpCat.{u} ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) 0
  have hH : (weakEquivalence A).IsInvertedBy H := fun _ _ g hg => by
    have hq : QuasiIso _ := hg
    have hi := (quasiIsoAt_iff_isIso_homologyMap _ 0).1 (hq.quasiIsoAt 0)
    exact hi
  have hiso : IsIso (H.map ((SimplicialObject.const _).map f)) :=
    (NatIso.isIso_map_iff (Localization.fac H hH L) _).1 (by
      rw [Functor.comp_map]; infer_instance)
  let Φ := (alternatingFaceMapComplex AddCommGrpCat.{u}).map
    (((SimplicialObject.whiskering _ _).obj F).map ((SimplicialObject.const _).map f))
  have hiso' : IsIso (HomologicalComplex.homologyMap Φ 0) := hiso
  have hb := bijective_f_zero_of_quasiIsoAt Φ (const_d_one_zero B) (const_d_one_zero C)
    ((quasiIsoAt_iff_isIso_homologyMap Φ 0).2 hiso')
  exact hb

/-- Test, at the canonical functor to the homotopy category: the map of constant simplicial
algebras on `f` becomes an isomorphism in `HomotopyCategory A` iff `f` is bijective. -/
theorem isIso_Q_map_const_iff {B C : CommAlgCat.{u} A} (f : B ⟶ C) :
    IsIso (((weakEquivalence A).Q : SimplicialObject (CommAlgCat.{u} A) ⥤ HomotopyCategory A).map
      ((SimplicialObject.const _).map f)) ↔ Function.Bijective f :=
  ⟨bijective_of_isIso_map_const _ f, fun hf =>
    Localization.inverts _ (weakEquivalence A) _ ((weakEquivalence_const_iff f).2 hf)⟩

/-- The Moore complex of the constant simplicial algebra on `B` is homotopy equivalent to
the underlying abelian group of `B` placed in degree `0` (extra degeneracy of a constant
augmented simplicial object). -/
def constHomotopyEquiv (B : CommAlgCat.{u} A) :
    HomotopyEquiv ((alternatingFaceMapComplex AddCommGrpCat.{u}).obj
      (((SimplicialObject.whiskering _ _).obj (forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙
        forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).obj
          ((SimplicialObject.const _).obj B)))
      ((ChainComplex.single₀ AddCommGrpCat.{u}).obj ((forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙
        forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}).obj B)) :=
  (HomotopyEquiv.ofIso ((alternatingFaceMapComplex AddCommGrpCat.{u}).mapIso
    (Functor.constComp _ B _))).trans
    (SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv
      (SimplicialObject.Augmented.ExtraDegeneracy.const _))

/-- Test, discreteness: the constant simplicial algebra on a discrete `A`-algebra `B` has
`πₙ = Hₙ` of its Moore complex zero for every `n ≥ 1`. -/
theorem isZero_homology_const (B : CommAlgCat.{u} A) (n : ℕ) (hn : 1 ≤ n) :
    IsZero (((alternatingFaceMapComplex AddCommGrpCat.{u}).obj
      (((SimplicialObject.whiskering _ _).obj (forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙
        forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).obj
          ((SimplicialObject.const _).obj B))).homology n) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by omega))
    ((constHomotopyEquiv B).toHomologyIso n)

/-- Test, `π₀`: the constant simplicial algebra on `B` has `π₀ = H₀` of its Moore complex
isomorphic to (the underlying abelian group of) `B`. -/
theorem nonempty_homology_zero_const_iso (B : CommAlgCat.{u} A) :
    Nonempty (((alternatingFaceMapComplex AddCommGrpCat.{u}).obj
      (((SimplicialObject.whiskering _ _).obj (forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙
        forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).obj
          ((SimplicialObject.const _).obj B))).homology 0 ≅
      (forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u}).obj B) :=
  ⟨(constHomotopyEquiv B).toHomologyIso 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _⟩

end AnimatedAlgebra

namespace Fin

/-- `(5², 7¹) = (5, 5, 7)`. -/
theorem repeatEach_two_one : List.ofFn (Fin.repeatEach ![2, 1] ![5, 7]) = [5, 5, 7] := by
  decide

/-- The first `a₀` entries of `(x₀^{a₀}, …, x_r^{a_r})` are `x₀` (blocks come in order). -/
theorem repeatEach_apply_of_lt {α : Type*} {r : ℕ} (a : Fin (r + 1) → ℕ) (x : Fin (r + 1) → α)
    (j : Fin (∑ i, a i)) (hj : (j : ℕ) < a 0) : Fin.repeatEach a x j = x 0 := by
  obtain ⟨k, rfl⟩ := finSigmaFinEquiv.surjective j
  rw [finSigmaFinEquiv_apply] at hj
  rw [Fin.repeatEach, Equiv.symm_apply_apply]
  congr 1
  by_contra hk
  have h1 : 0 < (k.1 : ℕ) := by
    by_contra h0
    exact hk (Fin.ext (by rw [Fin.val_zero]; omega))
  have h2 := Finset.single_le_sum (f := fun i : Fin k.1 => a (Fin.castLE k.1.2.le i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, h1⟩)
  have h3 : Fin.castLE k.1.2.le ⟨0, h1⟩ = (0 : Fin (r + 1)) := Fin.ext (by rw [Fin.val_zero]; rfl)
  simp only [h3] at h2
  omega

/-- Degenerate multiplicities: with every `aᵢ = 1` the tuple is `x` itself. -/
theorem repeatEach_one {α : Type*} {r : ℕ} (x : Fin r → α) (i : Fin r) :
    Fin.repeatEach (fun _ => 1) x (Fin.cast (by simp) i) = x i := by
  have : (Fin.cast (by simp) i : Fin (∑ _ : Fin r, 1)) =
      finSigmaFinEquiv ⟨i, ⟨0, Nat.one_pos⟩⟩ :=
    Fin.ext (by
      simp only [val_cast, zero_eta, isValue, finSigmaFinEquiv_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, val_eq_zero, add_zero])
  rw [this, Fin.repeatEach, Equiv.symm_apply_apply]

end Fin
