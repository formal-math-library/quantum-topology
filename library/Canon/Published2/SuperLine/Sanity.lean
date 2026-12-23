/-
Tests for the symmetric monoidal groupoid of graded lines.
-/
import Canon.CategoryTheory.Monoidal.Braided.TwoGroup
import Canon.Lemmas.Links2.GammaCategory.Exchange
import Canon.Lemmas.Links2.GammaCategory.UnderlyingSum
import Canon.Lemmas.Links2.SuperLine.Exchange
import Canon.Published2.GammaSpace.SumDiagram.Sanity
import Canon.Published2.GammaSpace.VerySpecial.Sanity
import Canon.Published2.SuperLine
import Canon.Published2.SuperLine.Tensor.Sanity
import Mathlib.LinearAlgebra.TensorProduct.Graded.External

/-!
# Tests for the symmetric monoidal groupoid of graded lines

* The exchange is that of graded modules with the sign of Koszul.
* The groupoid is a braided 2-group. The exchange of an odd line with itself is `-1`; over a field
  there is only one braiding with this value.
* In a sum diagram the isomorphisms at two odd lines in either order differ by a sign.
* The Γ-space is very special; its components are the elements of the Picard group in two degrees.
  Its simplicial set at `⟨1⟩` is the nerve of the groupoid, and its symmetric monoidal groupoid is
  that of graded lines, with the sign.
* The sign is not lost: no map from the Γ-space of a simplicial commutative monoid reaches the odd
  lines.
-/

namespace Published2.SuperLineSanity

open CategoryTheory MonoidalCategory HigherCat Simplicial
open SumDiagram SuperLine TensorProduct

universe u

variable {R : Type u} [CommRing R]

/-- The exchange of two lines on elements, with the sign of Koszul. -/
theorem exchange_tmul (L M : SuperLine R) (x : L.line) (y : M.line) :
    (exchange L M).hom.iso.hom.hom (x ⊗ₜ[R] y) =
      (((-1 : ℤˣ) ^ (L.degree * M.degree) : ℤˣ) : ℤ) • (y ⊗ₜ[R] x) :=
  rfl

/-- Every line has an inverse, and the groupoid is a braided 2-group. -/
instance isBraidedTwoGroup : IsBraidedTwoGroup (SuperLine R) where
  exists_tensor_inverse L := by
    obtain ⟨M, ⟨e⟩⟩ := SuperLineTensorSanity.exists_tensor_inverse L
    exact ⟨M, ⟨β_ L M ≪≫ e⟩, ⟨e⟩⟩

section Graded

open SuperLineTensorSanity DirectSum

/-- A graded line as a direct sum of its parts. -/
def toGraded (L : SuperLine R) : L.line →ₗ[R] ⨁ i, part L i :=
  lof R _ (fun i => part L i) L.degree ∘ₗ
    LinearMap.id.codRestrict (part L L.degree) fun x => by simp [part]

/-- The exchange of two lines is that of graded modules with the sign of Koszul. -/
theorem gradedComm_toGraded (L M : SuperLine R) (x : L.line) (y : M.line) :
    gradedComm R (fun i => part L i) (fun i => part M i) (toGraded L x ⊗ₜ toGraded M y) =
      TensorProduct.map (toGraded M) (toGraded L) ((exchange L M).hom.iso.hom.hom (x ⊗ₜ[R] y)) := by
  refine (gradedComm_of_tmul_of R _ _ _ _ _ _).trans ?_
  rw [exchange_tmul, map_zsmul, map_tmul, mul_comm]
  rfl

end Graded

/-- The exchange of an odd line with itself is `-1`. -/
theorem exchange_odd {L : SuperLine R} (h : L.degree = 1) (z : L.line ⊗[R] L.line) :
    (β_ L L).hom.iso.hom.hom z = -z := by
  rw [braiding_self_apply, h]
  exact (by decide : (((-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) : ℤˣ) : ℤ) = -1) ▸ neg_one_zsmul z

/-- The exchange of an even line with any line has no sign. -/
theorem exchange_even {L : SuperLine R} (h : L.degree = 0) (M : SuperLine R) (x : L.line)
    (y : M.line) : (β_ L M).hom.iso.hom.hom (x ⊗ₜ[R] y) = y ⊗ₜ x := by
  rw [braiding_tmul, h]
  simp

/-- Over the integers the exchange of an odd line with itself is not the identity. -/
theorem exchange_odd_ne_id {L : SuperLine ℤ} (h : L.degree = 1) : (β_ L L).hom ≠ 𝟙 (L ⊗ L) := by
  rw [Ne, braiding_self_eq_id_iff, h]
  decide

/-- If every line is isomorphic to the ring, as over a field, the sign of Koszul gives the only
braiding of the groupoid of graded lines for which the exchange of an odd line with itself is
`-1`. -/
theorem braiding_unique [Subsingleton (CommRing.Pic R)] (B : BraidedCategory (SuperLine R))
    (h : ∀ L : SuperLine R, L.degree = 1 → ∀ z, (B.braiding L L).hom.iso.hom.hom z = -z)
    (L M : SuperLine R) : B.braiding L M = exchange L M := by
  let S : BraidedCategory (SuperLine R) := symmetric.toBraidedCategory
  have hd (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  have key (a b : ZMod 2) :
      B.braiding (ofDegree R a) (ofDegree R b) = S.braiding (ofDegree R a) (ofDegree R b) := by
    refine Iso.ext ?_
    rcases hd a with rfl | rfl
    · exact (@braiding_tensorUnit_left _ _ _ B (ofDegree R b)).trans
        (@braiding_tensorUnit_left _ _ _ S (ofDegree R b)).symm
    · rcases hd b with rfl | rfl
      · exact (@braiding_tensorUnit_right _ _ _ B (ofDegree R 1)).trans
          (@braiding_tensorUnit_right _ _ _ S (ofDegree R 1)).symm
      · exact Hom.ext (Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun z =>
          (h (ofDegree R 1) rfl z).trans (exchange_odd (L := ofDegree R 1) rfl z).symm)))
  obtain ⟨e⟩ := nonempty_iso_ofDegree L
  obtain ⟨f⟩ := nonempty_iso_ofDegree M
  refine Iso.ext ((cancel_mono (f.hom ⊗ₘ e.hom)).1 ?_)
  refine (@BraidedCategory.braiding_naturality _ _ _ B _ _ _ _ e.hom f.hom).symm.trans ?_
  rw [key]
  exact @BraidedCategory.braiding_naturality _ _ _ S _ _ _ _ e.hom f.hom

/-- In a sum diagram the isomorphisms at two sets with odd lines change their sign with the order
of the sets. -/
theorem sum_odd {m : ℕ} (X : SumDiagram (SuperLine R) m) {S T U : Index m} (h : S.IsSum T U)
    (h' : T.IsSum S U) (hS : (X.obj S).degree = 1) (hT : (X.obj T).degree = 1)
    (x : (X.obj S).line) (y : (X.obj T).line) :
    (X.sum h).hom.iso.hom.hom (x ⊗ₜ[R] y) = -(X.sum h').hom.iso.hom.hom (y ⊗ₜ[R] x) := by
  have e : (((-1 : ℤˣ) ^ ((X.obj S).degree * (X.obj T).degree) : ℤˣ) : ℤ) = -1 := by
    rw [hS, hT]
    decide
  rw [← X.sum_comm h h']
  change (X.sum h').hom.iso.hom.hom ((exchange _ _).hom.iso.hom.hom (x ⊗ₜ[R] y)) = _
  rw [exchange_tmul, e, neg_one_zsmul, map_neg]

section Nerve

/-- Value. The simplicial set at `⟨1⟩` of the Γ-space is the nerve of the groupoid: its simplices
are the chains of isomorphisms of lines. -/
theorem nonempty_iso_nerve : Nonempty ((chains R).obj (1 : ℕ) ≅ nerve (SuperLine R)) :=
  ⟨nerveOneIso (SuperLine R)⟩

/-- Property. The Γ-space of graded lines is special. -/
theorem isSpecialGamma_chains : IsSpecialGamma (chains R) :=
  SumDiagramSanity.isSpecialGamma_gammaSpace

/-- The class of a line: its class in the Picard group, and its degree. -/
noncomputable def lineClass (L : SuperLine R) : Additive (CommRing.Pic R) × ZMod 2 :=
  (.ofMul (.mk R L.line), L.degree)

/-- Two lines have the same class exactly when they are isomorphic. -/
theorem lineClass_eq_iff (L M : SuperLine R) : lineClass L = lineClass M ↔ Nonempty (L ≅ M) :=
  Prod.ext_iff.trans <| (and_comm.trans (and_congr_right fun _ =>
    Additive.ofMul.injective.eq_iff.trans CommRing.Pic.mk_eq_mk_iff)).trans
      (nonempty_iso_iff L M).symm

/-- The class of a component of the space of chains of isomorphisms. -/
noncomputable def componentClass :
    SSet.π₀ ((chains R).obj (1 : ℕ)) → Additive (CommRing.Pic R) × ZMod 2 :=
  SSet.π₀.lift (fun x : ComposableArrows (gammaLevel (gammaCategory (SuperLine R)) 1) 0 =>
    lineClass ((underlying (SuperLine R)).obj (x.obj 0))) (by
      rintro _ _ ⟨e, rfl, rfl⟩
      exact (lineClass_eq_iff _ _).2 ⟨(Groupoid.isoEquivHom _ _).symm
        ((underlying (SuperLine R)).map (ComposableArrows.map' e 0 1))⟩)

/-- Two isomorphic lines are in one component, and all classes occur. -/
theorem bijective_componentClass : Function.Bijective (componentClass (R := R)) := by
  refine ⟨fun a b h => ?_, fun ⟨a, d⟩ => ?_⟩
  swap
  · obtain ⟨X, hX⟩ := (Functor.bijective_obj (underlying (SuperLine R))).2
      ⟨.of R a.toMul, inferInstanceAs (Module.Invertible R a.toMul), d⟩
    exact ⟨.mk (ComposableArrows.mk₀ X), (congrArg lineClass hX).trans
      (Prod.ext (congrArg Additive.ofMul CommRing.Pic.mk_eq_self) rfl)⟩
  obtain ⟨x, rfl⟩ := a.mk_surjective
  obtain ⟨y, rfl⟩ := b.mk_surjective
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨y, rfl⟩ := ComposableArrows.mk₀_surjective y
  obtain ⟨e⟩ := (lineClass_eq_iff _ _).1 h
  exact SSet.π₀.sound (nerve.edgeMk ((underlying (SuperLine R)).preimage e.hom))

/-- Value. The components of the Γ-space are the classes of lines, with the tensor product. -/
theorem nonempty_components_addEquiv (hX : IsSpecialGamma (chains R)) :
    letI := GammaSpace.componentMonoid hX
    Nonempty (SSet.π₀ ((chains R).obj (1 : ℕ)) ≃+ Additive (CommRing.Pic R) × ZMod 2) := by
  let := GammaSpace.componentMonoid hX
  refine ⟨⟨.ofBijective _ bijective_componentClass, fun a b => ?_⟩⟩
  obtain ⟨c, hc⟩ := (GammaSpace.bijective_components hX 2).2 ![a, b]
  obtain rfl : _ = a := congrFun hc 0
  obtain rfl : _ = b := congrFun hc 1
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  have h := GammaSpace.VerySpecialSanity.mapπ₀_fold hX (.mk (ComposableArrows.mk₀ x))
  refine (congrArg componentClass h).symm.trans ?_
  rw [show HigherCat.SegalGamma.fold = gammaFold from SegalGamma.hom_ext (by decide)]
  exact ((lineClass_eq_iff _ _).2 ⟨SumDiagram.sum x isSum_fold⟩).symm.trans
    (Prod.ext (congrArg Additive.ofMul CommRing.Pic.mk_tensor) rfl)

/-- Property. The Γ-space of graded lines is very special: every line has an inverse. -/
theorem isVerySpecial_chains : GammaSpace.IsVerySpecial (chains R) := by
  refine ⟨isSpecialGamma_chains, fun a => ?_⟩
  let := GammaSpace.componentMonoid (isSpecialGamma_chains (R := R))
  obtain ⟨e⟩ := nonempty_components_addEquiv (isSpecialGamma_chains (R := R))
  exact e.symm_apply_apply a ▸ (AddGroup.isAddUnit (e a)).map e.symm

/-- Characterisation. The symmetric monoidal category that the Γ-space carries at `⟨1⟩` is the
groupoid of graded lines, with its tensor product and with the sign of Koszul in the exchange. -/
theorem exists_braided_isEquivalence :
    letI := (segalDiagram_gammaCategory (SuperLine R)).monoidalCategory
    letI := (segalDiagram_gammaCategory (SuperLine R)).symmetricCategory
    ∃ F : gammaLevel (gammaCategory (SuperLine R)) 1 ⥤ SuperLine R,
      F.IsEquivalence ∧ Nonempty F.Braided :=
  ⟨underlying (SuperLine R), inferInstance, nonempty_braided_underlying (SuperLine R)⟩

open Published3.GammaCategory (swap swap_fst swap_snd swap_fold) in
/-- Non-example. The sign is not lost: if `1` and `-1` are different, a map from the Γ-space of a
simplicial commutative monoid to that of graded lines reaches no odd line, since the exchange of two
equal elements of the monoid is trivial. -/
theorem componentClass_of_gammaSpace (h : (-1 : R) ≠ 1) {A : SimplicialObject AddCommMonCat.{u + 1}}
    (ψ : GammaMonoid.gammaSpace.obj A ⟶ chains R)
    (c : SSet.π₀ ((GammaMonoid.gammaSpace.obj A).obj (1 : ℕ))) :
    (componentClass (SSet.mapπ₀ (ψ.app (1 : ℕ)) c)).2 = 0 := by
  obtain ⟨a, rfl⟩ := c.mk_surjective
  obtain ⟨b, hb, ha⟩ := Published3.GammaCategory.exists_fixed_vertex A a
  have n {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality f) (.op ⦋0⦌)) x
  let F : ComposableArrows (SumDiagram (SuperLine R) 2) 0 := (ψ.app (2 : ℕ)).app (.op ⦋0⦌) b
  have hD : (push swap).obj (F.obj 0) = F.obj 0 :=
    congrArg (fun F : ComposableArrows (SumDiagram (SuperLine R) 2) 0 => F.obj 0)
      ((n swap b).symm.trans (congrArg ((ψ.app (2 : ℕ)).app (.op ⦋0⦌)) hb))
  let G : ComposableArrows (SumDiagram (SuperLine R) 1) 0 := (ψ.app (1 : ℕ)).app (.op ⦋0⦌) a
  have hG : (push (SegalGamma.segalMorphism 2 0)).obj (F.obj 0) = G.obj 0 :=
    congrArg (fun F : ComposableArrows (SumDiagram (SuperLine R) 1) 0 => F.obj 0)
      ((n (SegalGamma.segalMorphism 2 0) b).symm.trans
        (congrArg ((ψ.app (1 : ℕ)).app (.op ⦋0⦌)) (ha 0)))
  have e {c d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swap ≫ c = d) :
      ((elements {0}).pre c).pre swap = (elements {0}).pre d := by
    subst h
    rfl
  have key := braiding_self_of_fixed hD isSum_fold (e swap_fst) (e swap_snd) (e swap_fold)
    (congrArg (fun X : SumDiagram (SuperLine R) 1 => X.obj (elements {0})) hG)
  exact ((braiding_self_eq_id_iff _).1 key).resolve_right h

/-- No map from the Γ-space of a simplicial commutative monoid to that of graded lines over the
integers is a weak equivalence at `⟨1⟩`. -/
theorem not_isWeakEquivalence_of_gammaSpace {A : SimplicialObject AddCommMonCat.{1}}
    (ψ : GammaMonoid.gammaSpace.obj A ⟶ chains ℤ) :
    ¬ IsWeakEquivalence (ψ.app (1 : ℕ)) := fun h => by
  obtain ⟨c, hc⟩ := (bijective_componentClass (R := ℤ)).2 (0, 1)
  obtain ⟨a, rfl⟩ := h.bijective_mapπ₀.2 c
  exact zero_ne_one ((componentClass_of_gammaSpace (by decide) ψ a).symm.trans
    (congrArg Prod.snd hc))

end Nerve

end Published2.SuperLineSanity
