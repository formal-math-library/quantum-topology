import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyCylinderMaps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionGluing
import Canon.Other.Proofs.TQFT.NonSemisimple.CoherenceMaps

/-!
# The product of states

For a pairing by the invariant, a product of two states has the class of the composite of either
of them with a cobordism that depends on the other alone. So the products of a pair have one
class, which is bilinear in the classes of the two states, and there is exactly one map `Pᵗ`.

Existence, uniqueness and associativity of composites, existence and uniqueness of the values,
and existence of pants and their uniqueness after composition with states are hypotheses here.

## Main results

* `Canon.exists_isProductState`, `Canon.IsStatePairing.exists_leftFactor`,
  `Canon.IsStatePairing.exists_rightFactor`;
* `Canon.IsStatePairing.exists_isPantsProduct`, `Canon.IsStatePairing.exists_isUnitMap`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

instance : IsEmpty ((empty r).disjointUnion (empty r)).surface.carrier :=
  inferInstanceAs (IsEmpty ((empty r).surface.carrier ⊕ (empty r).surface.carrier))

section Composites

variable (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')

include hC hA in
/-- A composite of three read from the other end. -/
theorem DecoratedCobordism.IsComposite.assoc {R S T U : DecoratedSurface r}
    {M : DecoratedCobordism R S} {N : DecoratedCobordism S T} {L : DecoratedCobordism T U}
    {MN NL K} (h₁ : IsComposite M N MN) (h₂ : IsComposite MN L K) (h₃ : IsComposite N L NL) :
    IsComposite M NL K := by
  obtain ⟨K', h₄⟩ := hC M NL
  exact h₄.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (hA M N L MN NL K K' h₁ h₂ h₃ h₄).symm

/-- An empty cylinder from the empty surface to the union of two. -/
private abbrev splitCylinder : DecoratedCobordism (empty r)
    ((empty r).disjointUnion (empty r)) :=
  (empty r).identityCylinder.relabel
    (Relabelling.ofIsEmpty emptySplit isOrientationPreserving_emptySplit)

private theorem isMappingCylinder_splitCylinder : (splitCylinder (r := r)).IsMappingCylinder
    emptySplit isOrientationPreserving_emptySplit :=
  (isIdentity_identityCylinder (empty r)).relabel
    (Relabelling.ofIsEmpty emptySplit isOrientationPreserving_emptySplit)

include hU in
/-- The composite of the empty cylinder with a cobordism out of two empty surfaces. -/
theorem isDiffeomorphic_changeEmptyIn_of_isComposite {A : DecoratedSurface r}
    {D : DecoratedCobordism (empty r) ((empty r).disjointUnion (empty r))}
    (hD' : D.IsMappingCylinder emptySplit isOrientationPreserving_emptySplit)
    {U U' : DecoratedCobordism ((empty r).disjointUnion (empty r)) A} (e : U.IsDiffeomorphic U')
    {Y : DecoratedCobordism (empty r) A} (h : IsComposite D U Y) :
    Y.IsDiffeomorphic U'.changeEmptyIn := by
  obtain ⟨-, ψ, ⟨hw, -⟩, -⟩ := hD'
  have : IsEmpty D.Carrier := Function.isEmpty fun x ↦ (ψ x).1
  exact hU D U' _ _ (h.of_isDiffeomorphic (isDiffeomorphic_refl _) e (isDiffeomorphic_refl _))
    (isComposite_changeEmptyIn D hw U')

variable {A B : DecoratedSurface r}

include hC hU hA in
/-- Entering from one empty surface commutes with composition. -/
theorem isComposite_changeEmptyIn_of_isComposite
    {U₁ : DecoratedCobordism ((empty r).disjointUnion (empty r)) A}
    {U₂ : DecoratedCobordism A B} {U} {V : DecoratedCobordism (empty r) A}
    (e : U₁.changeEmptyIn.IsDiffeomorphic V)
    (h : IsComposite U₁ U₂ U) : IsComposite V U₂ U.changeEmptyIn := by
  have : IsEmpty (splitCylinder (r := r)).Carrier := Prod.isEmpty_left
  have h₁ := isComposite_changeEmptyIn (splitCylinder (r := r)) rfl U₁
  obtain ⟨K, hK⟩ := hC (U₁.changeEmptyIn (B := empty r)) U₂
  exact hK.of_isDiffeomorphic e (isDiffeomorphic_refl _)
    (hU _ _ _ _ (h₁.assoc hC hA hK h) (isComposite_changeEmptyIn (splitCylinder (r := r)) rfl U))

private theorem isComposite_empty_left {S : DecoratedSurface r}
    (W : DecoratedCobordism (empty r) S) : IsComposite (empty r).identityCylinder W W :=
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  (isComposite_changeEmptyIn _ rfl W).of_isDiffeomorphic (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _) (isDiffeomorphic_changeEmptyIn_self W)

include hC hU hA in
/-- The union of two states is the first followed by a cobordism that depends on the second. -/
theorem exists_leftFactor_union (A : DecoratedSurface r)
    (W' : DecoratedCobordism (empty r) B) :
    ∃ G : DecoratedCobordism A (A.disjointUnion B), ∀ (W : DecoratedCobordism (empty r) A) U,
      DecoratedCobordism.IsDisjointUnion W W' U → IsComposite W G U.changeEmptyIn := by
  let L := (Relabelling.sumEmpty A (empty r)).symm
  obtain ⟨U₂, hU₂⟩ := exists_isDisjointUnion A.identityCylinder W'
  obtain ⟨G, hG⟩ := hC (A.identityCylinder.relabel L) U₂
  refine ⟨G, fun W U h ↦ ?_⟩
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  have h₁ := isDisjointUnion_emptyRight (E := empty r) (A := empty r) (B := empty r) W
    (empty r).identityCylinder rfl
  exact (isComposite_relabel_identityCylinder W L).assoc hC hA
    (isComposite_changeEmptyIn_of_isComposite hC hU hA (isDiffeomorphic_changeEmptyIn (W.relabel L))
      ((isComposite_identityCylinder W).disjointUnion (isComposite_empty_left W') h₁ hU₂ h)) hG

include hC hU hA in
/-- The union of two states is the second followed by a cobordism that depends on the first. -/
theorem exists_rightFactor_union (W : DecoratedCobordism (empty r) A) (B : DecoratedSurface r) :
    ∃ G : DecoratedCobordism B (A.disjointUnion B), ∀ (W' : DecoratedCobordism (empty r) B) U,
      DecoratedCobordism.IsDisjointUnion W W' U → IsComposite W' G U.changeEmptyIn := by
  let L := Relabelling.ofEmptyLeft (empty r) B
  obtain ⟨U₂, hU₂⟩ := exists_isDisjointUnion W B.identityCylinder
  obtain ⟨G, hG⟩ := hC (B.identityCylinder.relabel L) U₂
  refine ⟨G, fun W' U h ↦ ?_⟩
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  have h₁ := isDisjointUnion_emptyLeft (E := empty r) (A := empty r) (B := empty r) W'
    (empty r).identityCylinder rfl
  exact (isComposite_relabel_identityCylinder W' L).assoc hC hA
    (isComposite_changeEmptyIn_of_isComposite hC hU hA (isDiffeomorphic_changeEmptyIn
      (W'.relabel L))
      ((isComposite_empty_left W).disjointUnion (isComposite_identityCylinder W') h₁ hU₂ h)) hG

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)

include hC hA hP hZ in
/-- A test sees the composite of a state with a cobordism as the composite of the cobordism with
the test sees the state. -/
theorem IsStatePairing.exists_test {A B : DecoratedSurface r} (G : DecoratedCobordism A B)
    (N : DecoratedCobordism B (empty r)) :
    ∃ N' : DecoratedCobordism A (empty r), ∀ W X, IsComposite W G X → P B N X = P A N' W := by
  obtain ⟨N', hN⟩ := hC G N
  refine ⟨N', fun W X h ↦ ?_⟩
  obtain ⟨⟨C, hc⟩, hv⟩ := hP B N X
  exact (hZ C).unique (hv C hc) ((hP A N' W).2 C (h.assoc hC hA hc hN))

include hU hP hZ in
/-- Two composites of a state with a cobordism have one class. -/
theorem IsStatePairing.vector_eq {A B : DecoratedSurface r} {G : DecoratedCobordism A B}
    {W : DecoratedCobordism (empty r) A} {X X'} (h : IsComposite W G X) (h' : IsComposite W G X') :
    universalSpace.vector (P B) X = universalSpace.vector (P B) X' :=
  universalSpace.ext_evaluate fun N ↦ by
    rw [universalSpace.evaluate_vector, universalSpace.evaluate_vector]
    exact hP.eq_of_isDiffeomorphic hZ (hU W G X X' h h') (isDiffeomorphic_refl N)

variable (hQ : ∀ k l n : ℤ, n = k + l → ∃ Q : DecoratedCobordism
    ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n), Q.IsPants k l)
  (hQu : ∀ {k l n : ℤ} {B : DecoratedSurface r} {I I' : DecoratedCobordism B B}
    {Q Q' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} {K K'},
      Q.IsPants k l → Q'.IsPants k l → I.IsIdentity → I'.IsIdentity →
        DecoratedCobordism.IsDisjointUnion I Q K → DecoratedCobordism.IsDisjointUnion I' Q' K' →
          ∀ {W X X'}, IsComposite W K X → IsComposite W K' X' →
            universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
              universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X')
  {S T : DecoratedSurface r} {m n : ℤ}

include hC hQ in
/-- Every pair of states has a product. -/
theorem exists_isProductState
    (W : DecoratedCobordism (empty r) (S.disjointUnion (gradingSphere r (-m))))
    (W' : DecoratedCobordism (empty r) (T.disjointUnion (gradingSphere r (-n)))) :
    ∃ X, IsProductState W W' X := by
  obtain ⟨U, hW⟩ := exists_isDisjointUnion W W'
  obtain ⟨Q, hQ'⟩ := hQ (-m) (-n) (-(m + n)) (by ring)
  obtain ⟨K, hK⟩ := exists_isDisjointUnion (S.disjointUnion T).identityCylinder Q
  obtain ⟨Y, hY⟩ := hC (splitCylinder (r := r)) U
  obtain ⟨Z, hZ⟩ := hC Y (((S.disjointUnion (gradingSphere r (-m))).disjointUnion
    (T.disjointUnion (gradingSphere r (-n)))).identityCylinder.relabel
      (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n))))
  obtain ⟨X, hX⟩ := hC Z K
  exact ⟨X, splitCylinder, U, _, _, Q, K, Y, Z,
    isMappingCylinder_splitCylinder, hW, isMappingCylinder_sumFour _ _ _ _,
    isIdentity_identityCylinder _, hQ', hK, hY, hZ, hX⟩

include hC hU hA hP hZ hQu in
/-- A product has the class of the union followed by the exchange and any pants. -/
theorem IsStatePairing.vector_eq_exchange
    {Q₀ : DecoratedCobordism ((gradingSphere r (-m)).disjointUnion (gradingSphere r (-n)))
      (gradingSphere r (-(m + n)))} (hQ₀ : Q₀.IsPants (-m) (-n))
    {K₀ : DecoratedCobordism
      ((S.disjointUnion T).disjointUnion ((gradingSphere r (-m)).disjointUnion
        (gradingSphere r (-n))))
      ((S.disjointUnion T).disjointUnion (gradingSphere r (-(m + n))))}
    (hK₀ : DecoratedCobordism.IsDisjointUnion (S.disjointUnion T).identityCylinder Q₀ K₀) {G}
    (hG : IsComposite (((S.disjointUnion (gradingSphere r (-m))).disjointUnion
      (T.disjointUnion (gradingSphere r (-n)))).identityCylinder.relabel
        (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n)))) K₀ G)
    {W W' X} (h : IsProductState W W' X) {U} (hW : DecoratedCobordism.IsDisjointUnion W W' U) {X₀}
    (hX₀ : IsComposite U.changeEmptyIn G X₀) :
    universalSpace.vector (P _) X = universalSpace.vector (P _) X₀ := by
  obtain ⟨D, U', R, I, Q, K, Y, Z, hD', hU', hR, hI, hQ', hK, hY, hZ', hX'⟩ := h
  have eY := isDiffeomorphic_changeEmptyIn_of_isComposite hU hD'
    (hU'.isDiffeomorphic hW (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)) hY
  obtain ⟨X₁, hX₁⟩ := hC Z K₀
  refine (hQu hQ' hQ₀ hI (isIdentity_identityCylinder _) hK hK₀ hX' hX₁).trans
    (hP.vector_eq hU hZ ?_ hX₀)
  exact (hZ'.of_isDiffeomorphic eY (hR.isDiffeomorphic (isMappingCylinder_sumFour _ _ _ _))
    (isDiffeomorphic_refl _)).assoc hC hA hX₁ hG

include hC hU hA hP hZ hQ hQu in
/-- The products arise from the unions by one cobordism, up to the class. -/
theorem IsStatePairing.exists_exchange (S T : DecoratedSurface r) (m n : ℤ) :
    ∃ G : DecoratedCobordism ((S.disjointUnion (gradingSphere r (-m))).disjointUnion
        (T.disjointUnion (gradingSphere r (-n))))
      ((S.disjointUnion T).disjointUnion (gradingSphere r (-(m + n)))),
      ∀ W W' X, IsProductState W W' X → ∀ U, DecoratedCobordism.IsDisjointUnion W W' U →
        ∀ X₀, IsComposite U.changeEmptyIn G X₀ →
          universalSpace.vector (P _) X = universalSpace.vector (P _) X₀ := by
  obtain ⟨Q₀, hQ₀⟩ := hQ (-m) (-n) (-(m + n)) (by ring)
  obtain ⟨K₀, hK₀⟩ := exists_isDisjointUnion (S.disjointUnion T).identityCylinder Q₀
  obtain ⟨G, hG⟩ := hC (((S.disjointUnion (gradingSphere r (-m))).disjointUnion
    (T.disjointUnion (gradingSphere r (-n)))).identityCylinder.relabel
      (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n)))) K₀
  exact ⟨G, fun W W' X h U hW X₀ hX₀ ↦
    hP.vector_eq_exchange hC hU hA hZ hQu hQ₀ hK₀ hG h hW hX₀⟩

include hC hU hA hP hZ hQ hQu in
/-- A product has the class of the first state followed by a cobordism that depends on the
second. -/
theorem IsStatePairing.exists_leftFactor (S : DecoratedSurface r) (m : ℤ)
    (W' : DecoratedCobordism (empty r) (T.disjointUnion (gradingSphere r (-n)))) :
    ∃ G : DecoratedCobordism (S.disjointUnion (gradingSphere r (-m)))
      ((S.disjointUnion T).disjointUnion (gradingSphere r (-(m + n)))),
      ∀ W X, IsProductState W W' X → ∀ X₀, IsComposite W G X₀ →
        universalSpace.vector (P _) X = universalSpace.vector (P _) X₀ := by
  obtain ⟨G₁, h₁⟩ := exists_leftFactor_union hC hU hA (S.disjointUnion _) W'
  obtain ⟨G₂, h₂⟩ := hP.exists_exchange hC hU hA hZ hQ hQu S T m n
  obtain ⟨G, hG⟩ := hC G₁ G₂
  refine ⟨G, fun W X h X₀ hX₀ ↦ ?_⟩
  obtain ⟨U, hW⟩ := exists_isDisjointUnion W W'
  obtain ⟨X₁, hX₁⟩ := hC (U.changeEmptyIn (B := empty r)) G₂
  exact (h₂ W W' X h U hW X₁ hX₁).trans
    (hP.vector_eq hU hZ ((h₁ W U hW).assoc hC hA hX₁ hG) hX₀)

include hC hU hA hP hZ hQ hQu in
/-- A product has the class of the second state followed by a cobordism that depends on the
first. -/
theorem IsStatePairing.exists_rightFactor
    (W : DecoratedCobordism (empty r) (S.disjointUnion (gradingSphere r (-m))))
    (T : DecoratedSurface r) (n : ℤ) :
    ∃ G : DecoratedCobordism (T.disjointUnion (gradingSphere r (-n)))
      ((S.disjointUnion T).disjointUnion (gradingSphere r (-(m + n)))),
      ∀ W' X, IsProductState W W' X → ∀ X₀, IsComposite W' G X₀ →
        universalSpace.vector (P _) X = universalSpace.vector (P _) X₀ := by
  obtain ⟨G₁, h₁⟩ := exists_rightFactor_union hC hU hA W (T.disjointUnion _)
  obtain ⟨G₂, h₂⟩ := hP.exists_exchange hC hU hA hZ hQ hQu S T m n
  obtain ⟨G, hG⟩ := hC G₁ G₂
  refine ⟨G, fun W' X h X₀ hX₀ ↦ ?_⟩
  obtain ⟨U, hW⟩ := exists_isDisjointUnion W W'
  obtain ⟨X₁, hX₁⟩ := hC (U.changeEmptyIn (B := empty r)) G₂
  exact (h₂ W W' X h U hW X₁ hX₁).trans
    (hP.vector_eq hU hZ ((h₁ W' U hW).assoc hC hA hX₁ hG) hX₀)

include hC hU hA hP hZ hQ hQu in
/-- The class of a product is bilinear in the classes of the two states. -/
theorem IsStatePairing.exists_bilinear (S T : DecoratedSurface r) (m n : ℤ) :
    ∃ b : decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m))) →ₗ[ℂ]
        decoratedStateSpace P (T.disjointUnion (gradingSphere r (-n))) →ₗ[ℂ]
          decoratedStateSpace P ((S.disjointUnion T).disjointUnion (gradingSphere r (-(m + n)))),
      ∀ W W' X, IsProductState W W' X →
        b (universalSpace.vector _ W) (universalSpace.vector _ W') = universalSpace.vector _ X := by
  choose G hG using fun W' ↦
    hP.exists_leftFactor hC hU hA hZ hQ hQu (T := T) (n := n) S m W'
  choose G' hG' using fun W ↦
    hP.exists_rightFactor hC hU hA hZ hQ hQu (S := S) (m := m) W T n
  choose X hX' using fun W W' ↦ exists_isProductState hC hQ (S := S) (T := T) (m := m) (n := n) W W'
  have heq : ∀ {A} {x y : DecoratedCobordism (empty r) A},
      universalSpace.vector (P A) x = universalSpace.vector (P A) y → ∀ N, P A N x = P A N y :=
    fun h N ↦ by simpa using congrArg (universalSpace.evaluate N) h
  have hl : ∀ W' N, ∃ N', ∀ W, P _ N (X W W') = P _ N' W := fun W' N ↦
    (hP.exists_test hC hA hZ (G W') N).imp fun N' h W ↦ by
      obtain ⟨X₀, h₀⟩ := hC W (G W')
      exact (heq (hG W' W _ (hX' W W') X₀ h₀) N).trans (h W X₀ h₀)
  have hr : ∀ W N, ∃ N', ∀ W', P _ N (X W W') = P _ N' W' := fun W N ↦
    (hP.exists_test hC hA hZ (G' W) N).imp fun N' h W' ↦ by
      obtain ⟨X₀, h₀⟩ := hC W' (G' W)
      exact (heq (hG' W W' _ (hX' W W') X₀ h₀) N).trans (h W' X₀ h₀)
  let fl := fun W' ↦ universalSpace.map (fun W ↦ X W W') (hl W')
  let fr := fun W ↦ universalSpace.map (fun W' ↦ X W W') (hr W)
  let Φ := Finsupp.linearCombination ℂ fr
  have key : ∀ W' x, Φ x (universalSpace.vector _ W') = fl W' (Submodule.Quotient.mk x) :=
    fun W' x ↦ by
      induction x using Finsupp.induction_linear with
      | zero => simp [Φ]
      | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, Submodule.Quotient.mk_add,
        map_add]
      | single W c =>
        rw [Finsupp.linearCombination_single, ← mul_one c, ← Finsupp.smul_single',
          Submodule.Quotient.mk_smul, map_smul, LinearMap.smul_apply, mul_one]
        exact congrArg (c • ·) ((universalSpace.map_vector (fun V ↦ X W V) (hr W) W').trans
          (universalSpace.map_vector (fun V ↦ X V W') (hl W') W).symm)
  refine ⟨Submodule.liftQ _ Φ fun x hx ↦ LinearMap.ext_on_range universalSpace.span_vector
    fun W' ↦ (key W' x).trans ?_, fun W W' X' h ↦ ?_⟩
  · rw [(Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
    rfl
  · obtain ⟨X₀, h₀⟩ := hC W (G W')
    refine Eq.trans ?_ ((hG W' W _ (hX' W W') X₀ h₀).trans (hG W' W X' h X₀ h₀).symm)
    show Φ (Finsupp.single W 1) _ = _
    rw [Finsupp.linearCombination_single, one_smul]
    exact universalSpace.map_vector (fun V ↦ X W V) (hr W) W'

include hC hU hA hP hZ hQ hQu in
/-- There is exactly one linear map that takes the classes of two states to those of their
products. -/
theorem IsStatePairing.exists_isPantsProduct (S T : DecoratedSurface r) :
    ∃ F, IsPantsProduct P S T F := by
  classical
  choose b hb using hP.exists_bilinear hC hU hA hZ hQ hQu S T
  let L : ∀ m : ℤ, decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m))) →ₗ[ℂ]
      gradedStateSpace P T →ₗ[ℂ] gradedStateSpace P (S.disjointUnion T) := fun m ↦
    (DirectSum.toModule ℂ ℤ _ fun n ↦
      ((b m n).compr₂ (DirectSum.lof ℂ ℤ
        (fun k ↦ decoratedStateSpace P ((S.disjointUnion T).disjointUnion (gradingSphere r (-k))))
        (m + n))).flip).flip
  refine ⟨TensorProduct.lift (DirectSum.toModule ℂ ℤ _ L), fun m n W W' X h ↦ ?_, fun G hG ↦ ?_⟩
  · simp only [TensorProduct.lift.tmul, DirectSum.toModule_lof, L, LinearMap.flip_apply,
      LinearMap.compr₂_apply, hb m n W W' X h]
  refine TensorProduct.ext (DirectSum.linearMap_ext _ fun m ↦
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ DirectSum.linearMap_ext _ fun n ↦
      LinearMap.ext_on_range universalSpace.span_vector fun W' ↦ ?_)
  obtain ⟨X, h⟩ := exists_isProductState hC hQ W W'
  show G (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ]
      DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W')) =
    TensorProduct.lift (DirectSum.toModule ℂ ℤ _ L) (DirectSum.lof ℂ ℤ _ m
      (universalSpace.vector _ W) ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W'))
  simp only [TensorProduct.lift.tmul, DirectSum.toModule_lof, L, LinearMap.flip_apply,
    LinearMap.compr₂_apply, hb m n W W' X h]
  exact hG m n W W' X h

include hC in
/-- The unit map exists when unit balls have one class after every composition. -/
theorem IsStatePairing.exists_isUnitMap
    (hB : ∃ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall)
    (hBu : ∀ {T : DecoratedSurface r} (B B' : DecoratedCobordism (empty r) (gradingSphere r (-0)))
      (C : DecoratedCobordism (gradingSphere r (-0)) T) X X', B.IsUnitBall → B'.IsUnitBall →
        IsComposite B C X → IsComposite B' C X' →
          universalSpace.vector (P T) X = universalSpace.vector (P T) X') :
    ∃ u, IsUnitMap P u := by
  obtain ⟨B, hB⟩ := hB
  let L := DecoratedSurface.Relabelling.ofEmptyLeft (empty r) (gradingSphere r (-0))
  have hL : ((gradingSphere r (-0)).identityCylinder.relabel L).IsMappingCylinder
      (leftUnitor _).symm (isOrientationPreserving_leftUnitor _).symm_diffeomorph :=
    (isIdentity_identityCylinder _).relabel L
  obtain ⟨X, hX'⟩ := hC B ((gradingSphere r (-0)).identityCylinder.relabel L)
  refine ⟨LinearMap.toSpanSingleton ℂ _ (DirectSum.lof ℂ ℤ _ 0 (universalSpace.vector _ X)),
    ⟨X, B, _, hB, hL, hX'⟩, ?_⟩
  rintro X' ⟨B', C', hB', hC', hX''⟩
  rw [LinearMap.toSpanSingleton_apply, one_smul]
  exact congrArg _ (hBu B B' _ X X' hB hB' hX'
    (hX''.of_isDiffeomorphic (isDiffeomorphic_refl B') (hC'.isDiffeomorphic hL)
      (isDiffeomorphic_refl X')))

end Composites

end Canon

end
