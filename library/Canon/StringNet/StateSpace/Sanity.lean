import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.VecGFlat
import Canon.Lemmas.StringNet.VecGWord
import Canon.StringNet.StateSpace

/-!
# Tests for the state space of a cell decomposition

Tests of `StringNet.stateSpace`, the state space `H(Σ, Δ)` of a cell decomposition.

The state space is written with a representative of every class of simple objects, a first
side of every face and an orientation of every edge. The first tests show that these choices
do not matter.

* Objects isomorphic to the representatives of the labels give an isomorphic summand.
* In a pivotal category, where the morphisms from the unit object to a tensor product only
  depend on the cyclic order of the factors, other first sides of the faces give an isomorphic
  state space, summand by summand.
* In a multifusion category another orientation of the edges gives an isomorphic state space:
  the summand of a labelling corresponds to the summand of the labelling with the dual classes
  on the edges whose orientation is reversed.

The state space is spanned by the coloured cell decompositions, which have a morphism from the
unit object for every face.

The other tests are values for the category of graded vector spaces of a finite group `G` with
any 3-cocycle, a spherical fusion category whose simple objects are the elements of `G`.

* The value: the state space has a basis indexed by the flat labellings of the edges by
  elements of `G`, those whose product along every face is trivial.
* The torus glued from a square, the example of a cell decomposition in the source: the flat
  labellings are the commuting pairs, 18 of the 36 pairs for the symmetric group on three
  letters.
* The theta graph on the sphere: dimension `|G|`, where products around the vertices would
  give `|G|²`.
* A triangle on the sphere: the summand of the labels `a, b, c` is a line when `a * b * c = 1`
  and zero otherwise, so the order of the sides of a face matters.
* A labelling that contributes nothing: on the loop on the sphere only the trivial label does.
-/

namespace StringNet

namespace StateSpaceSanity

universe w v u t

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB
open scoped TensorProduct DirectSum

section Choices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The choice of the representatives of the classes of simple objects is harmless: for objects
`X e` isomorphic to the representatives of the labels `l e`, the tensor product over the faces
of the spaces of vertex colours for the colours `X` is isomorphic to the summand of `l`. -/
theorem nonempty_linearEquiv_labelSpace (l : E → SimpleClass C) (X : E → C)
    (h : ∀ e, Nonempty (X e ≅ (l e).out)) :
    Nonempty ((⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) ≃ₗ[k]
      labelSpace k C M o base l) :=
  nonempty_linearEquiv_labelSpace_of_iso k l X h

open Classical in
/-- The choice of the representatives is harmless for the whole state space: any objects `X l e`
isomorphic to the representatives of the classes `l e` give a space isomorphic to it. -/
theorem nonempty_linearEquiv_stateSpace (hbase : ∀ f, M.face (base f) = f)
    (X : (E → SimpleClass C) → E → C) (h : ∀ l e, Nonempty (X l e ≅ (l e).out)) :
    Nonempty ((⨁ l, ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (X l) f)) ≃ₗ[k]
      stateSpace k C M o ⟨base, hbase⟩) :=
  ⟨DFinsupp.mapRange.linearEquiv fun l =>
    (nonempty_linearEquiv_labelSpace k M o base l (X l) (h l)).some⟩

/-- The choice of the first side of every face is harmless: in a pivotal category, where the
space of morphisms from the unit object to a tensor product only depends on the cyclic order
of the factors, the state spaces for two choices of first sides are isomorphic, by an
isomorphism that maps the summand of every labelling to the summand of the same labelling. -/
theorem exists_linearEquiv_stateSpace_base [MonoidalPreadditive C] [MonoidalLinear k C]
    [PivotalCategoryB C] (base' : F → D) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M.face (base' f) = f) :
    ∃ T : stateSpace k C M o ⟨base, hbase⟩ ≃ₗ[k] stateSpace k C M o ⟨base', hbase'⟩,
      ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        ∃ y, T (labelIncl k C M o base l x) = labelIncl k C M o base' l y :=
  StringNet.exists_linearEquiv_stateSpace_base k M o hbase hbase'

open Classical in
/-- The choice of the orientation of the edges is harmless, and reversing an edge replaces its
label by the dual class: in a multifusion category the state spaces for two orientations are
isomorphic, by an isomorphism that maps the summand of a labelling `l` to the summand of the
labelling that agrees with `l` on the edges on which the orientations agree and gives the dual
class of `l e` to the edges `e` on which they differ. -/
theorem exists_linearEquiv_stateSpace_orientation [IsMultifusion k C] (o' : Orientation M)
    (hbase : ∀ f, M.face (base f) = f) :
    ∃ T : stateSpace k C M o ⟨base, hbase⟩ ≃ₗ[k] stateSpace k C M o' ⟨base, hbase⟩,
      ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        ∃ y, T (labelIncl k C M o base l x) =
          labelIncl k C M o' base (fun e =>
            if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e else SimpleClass.dual k (l e)) y :=
  StringNet.exists_linearEquiv_stateSpace_orientation k M o o' base

/-- The state space is spanned by the coloured cell decompositions: a labelling `l` of the edges
and, for every face `f`, a morphism `φ f` from the unit object to the product of the labels of the
sides of `f`. -/
theorem span_tprod_eq_top (hbase : ∀ f, M.face (base f) = f) :
    Submodule.span k {x : stateSpace k C M o ⟨base, hbase⟩ | ∃ (l : E → SimpleClass C)
      (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
        x = labelIncl k C M o base l (PiTensorProduct.tprod k φ)} = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro x -
  change (⨁ l : E → SimpleClass C, labelSpace k C M o base l) at x
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of l y =>
    have hy : y ∈ Submodule.span k (Set.range (PiTensorProduct.tprod k
        (s := fun f => 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))) := by
      rw [PiTensorProduct.span_tprod_eq_top]
      trivial
    refine Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span (labelIncl k C M o base l) hy)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨l, φ, rfl⟩
  | add x y hx hy => exact add_mem hx hy

end Choices

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- For graded vector spaces of a finite group `G`, the state space of a cell decomposition has
a basis indexed by the flat labellings: the labellings of the edges by elements of `G` whose
product along every face, read counterclockwise and inverted on the sides that are not
positive, is trivial. -/
theorem finrank_stateSpace_vecG [Finite G] (hbase : ∀ f, M.face (base f) = f) :
    Module.finrank k (stateSpace k (VecG k ω) M o ⟨base, hbase⟩) =
      Nat.card {c : E → G // ∀ f, ((walk M (base f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1} :=
  StringNet.finrank_stateSpace_vecG ω M o base

open Classical in
/-- The summand of a labelling of the edges by elements of `G` is a line when the labelling is
flat and is zero otherwise. -/
theorem finrank_range_labelIncl_vecG (c : E → G) :
    Module.finrank k (LinearMap.range
      (labelIncl k (VecG k ω) M o base fun e => simpleClassEquiv k ω (c e))) =
      if ∀ f, ((walk M (base f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1 then 1 else 0 := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have := fun X Y : VecG k ω => finite_hom X Y
  have hinj : Function.Injective
      (labelIncl k (VecG k ω) M o base fun e => simpleClassEquiv k ω (c e)) :=
    DirectSum.of_injective (β := fun l => labelSpace k (VecG k ω) M o base l) _
  rw [LinearMap.finrank_range_of_inj hinj]
  refine (PiTensorProduct.finrank_eq_prod fun f : F =>
    (𝟙_ (VecG k ω) ⟶ boundaryWord M o base
      (fun e => (simpleClassEquiv k ω (c e)).out) f)).trans ?_
  simp_rw [finrank_unit_hom_boundaryWord, classDeg_simpleClassEquiv, Finset.prod_ite_zero,
    Finset.prod_const_one]
  refine (if_congr ⟨fun h f => h f (Finset.mem_univ f), fun h f _ => h f⟩ rfl rfl).trans ?_
  congr

/-- The torus glued from a square: a labelling is a pair of elements of `G`, one for each of the
two edges, and it is flat when the two commute. So the state space of graded vector spaces of
`G` has a basis indexed by the commuting pairs. -/
theorem finrank_stateSpace_oneSquareTorus_vecG [Finite G] :
    Module.finrank k
        (stateSpace k (VecG k ω) oneSquareTorus oneSquareTorusOrientation
          ⟨fun _ => 0, by decide⟩) =
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} := by
  rw [finrank_stateSpace_vecG]
  have h : ∀ c : Fin 2 → G, ((walk oneSquareTorus 0).map fun d =>
      if oneSquareTorusOrientation.1 d = true then c (oneSquareTorus.edge d)
      else (c (oneSquareTorus.edge d))⁻¹).prod =
        c 0 * (c 1 * ((c 0)⁻¹ * ((c 1)⁻¹ * 1))) := by
    intro c
    rw [walk_oneSquareTorus]
    rfl
  refine Nat.card_congr (Equiv.subtypeEquiv (finTwoArrowEquiv G) fun c => ?_)
  simp only [h, forall_const]
  rw [mul_one, ← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  exact Iff.rfl

/-- The torus glued from a square, for the symmetric group on three letters: of the 36
labellings, the 18 commuting pairs are flat. -/
theorem finrank_stateSpace_oneSquareTorus_perm3 {k : Type u} [Field k]
    (ω : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) :
    Module.finrank k
        (stateSpace k (VecG k ω) oneSquareTorus oneSquareTorusOrientation
          ⟨fun _ => 0, by decide⟩) = 18 := by
  rw [finrank_stateSpace_oneSquareTorus_vecG, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- The theta graph on the sphere: its three faces have two sides each, so a labelling is flat
when the three edges carry the same element, and the state space of graded vector spaces of `G`
has dimension the order of `G`. (Products around the two vertices instead of the three faces
would leave `|G|²` labellings.) -/
theorem finrank_stateSpace_thetaSphere_vecG [Finite G] :
    Module.finrank k (stateSpace k (VecG k ω) thetaSphere thetaSphereOrientation
      ⟨![0, 1, 2], by decide⟩) = Nat.card G := by
  rw [finrank_stateSpace_vecG]
  have h : ∀ (c : Fin 3 → G) (f : Fin 3), ((walk thetaSphere (![0, 1, 2] f)).map fun d =>
      if thetaSphereOrientation.1 d = true then c (thetaSphere.edge d)
      else (c (thetaSphere.edge d))⁻¹).prod = c f * ((c (f + 1))⁻¹ * 1) := by
    intro c f
    rw [walk_thetaSphere]
    fin_cases f <;> rfl
  simp only [h, mul_one, mul_inv_eq_one]
  refine Nat.card_congr ⟨fun c => c.1 0, fun g => ⟨fun _ => g, fun _ => rfl⟩, fun c => ?_,
    fun g => rfl⟩
  refine Subtype.ext (funext fun i => ?_)
  have h0 := c.2 0
  have h1 := c.2 1
  fin_cases i
  · rfl
  · exact h0
  · exact h0.trans h1

/-- A triangle on the sphere, with the labels `a, b, c` on its sides in counterclockwise order:
the summand of the labelling is a line when `a * b * c = 1` and is zero otherwise. For elements
that do not commute, the labels `a, b, (a * b)⁻¹` are admissible and the labels
`b, a, (a * b)⁻¹` are not. -/
theorem finrank_range_labelIncl_triangleSphere_vecG [DecidableEq G] (a b c : G) :
    Module.finrank k (LinearMap.range
      (M₂ := stateSpace k (VecG k ω) triangleSphere triangleSphereOrientation
        ⟨![0, 3], by decide⟩)
      (labelIncl k (VecG k ω) triangleSphere triangleSphereOrientation ![0, 3]
        fun e => simpleClassEquiv k ω (![a, b, c] e))) =
      if a * b * c = 1 then 1 else 0 := by
  rw [finrank_range_labelIncl_vecG]
  have h0 : ((walk triangleSphere (![0, 3] 0)).map fun d =>
      if triangleSphereOrientation.1 d = true then ![a, b, c] (triangleSphere.edge d)
      else (![a, b, c] (triangleSphere.edge d))⁻¹).prod = a * (b * (c * 1)) := by
    rw [show (![0, 3] 0 : Fin 6) = 0 from rfl, walk_triangleSphere_zero]
    rfl
  have h1 : ((walk triangleSphere (![0, 3] 1)).map fun d =>
      if triangleSphereOrientation.1 d = true then ![a, b, c] (triangleSphere.edge d)
      else (![a, b, c] (triangleSphere.edge d))⁻¹).prod = a⁻¹ * (c⁻¹ * (b⁻¹ * 1)) := by
    rw [show (![0, 3] 1 : Fin 6) = 3 from rfl, walk_triangleSphere_three]
    rfl
  have hiff : (∀ f : Fin 2, ((walk triangleSphere (![0, 3] f)).map fun d =>
      if triangleSphereOrientation.1 d = true then ![a, b, c] (triangleSphere.edge d)
      else (![a, b, c] (triangleSphere.edge d))⁻¹).prod = 1) ↔ a * b * c = 1 := by
    rw [Fin.forall_fin_two, h0, h1, mul_one, mul_one, ← mul_assoc]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [eq_inv_of_mul_eq_one_right h]
    group
  simp only [hiff]

/-- A loop on the sphere bounds a disc on either side, so only the trivial label is flat: the
state space of graded vector spaces of any finite group is a line. -/
theorem finrank_stateSpace_loopSphere_vecG [Finite G] :
    Module.finrank k (stateSpace k (VecG k ω) loopSphere loopSphereOrientation
      ⟨id, by decide⟩) = 1 := by
  rw [finrank_stateSpace_vecG]
  have h : ∀ (c : Fin 1 → G), (∀ f : Fin 2, ((walk loopSphere (id f)).map fun d =>
      if loopSphereOrientation.1 d = true then c (loopSphere.edge d)
      else (c (loopSphere.edge d))⁻¹).prod = 1) ↔ c 0 = 1 := by
    intro c
    have h0 : ((walk loopSphere (id 0)).map fun d =>
        if loopSphereOrientation.1 d = true then c (loopSphere.edge d)
        else (c (loopSphere.edge d))⁻¹).prod = c 0 * 1 := by
      rw [id, walk_loopSphere]
      rfl
    have h1 : ((walk loopSphere (id 1)).map fun d =>
        if loopSphereOrientation.1 d = true then c (loopSphere.edge d)
        else (c (loopSphere.edge d))⁻¹).prod = (c 0)⁻¹ * 1 := by
      rw [id, walk_loopSphere]
      rfl
    rw [Fin.forall_fin_two, h0, h1, mul_one, mul_one, inv_eq_one, and_self]
  simp only [h]
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (funext fun i => ?_)⟩, ⟨⟨fun _ => 1, rfl⟩⟩⟩
  rw [Subsingleton.elim i 0, a.2, b.2]

end VecG

end StateSpaceSanity

end StringNet
