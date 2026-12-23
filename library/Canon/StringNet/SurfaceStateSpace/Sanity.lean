import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.Mirror
import Canon.Lemmas.StringNet.VecGFlat
import Canon.Lemmas.StringNet.VecGWord
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.StringNet.StateSpace
import Canon.StringNet.SurfaceStateSpace

/-!
# Tests for the Turaev–Viro state space of a surface

Tests of `StringNet.surfaceStateSpace`, the state space `H(N)` of a combinatorial map.

* It is the state space `StringNet.stateSpace` of the cell decomposition, which the string-net
  model is compared with.

The space is written with a representative of every class of labellings, a first side of
every face and an orientation of every edge. The next tests show that these choices do not
matter.

* Any simple objects in the classes of a labelling give a state space of the labelled surface
  that is isomorphic to the summand of the labelling.
* Other first sides of the faces give an isomorphic state space, summand by summand.
* Another orientation of the edges gives an isomorphic state space: the summand of a labelling
  corresponds to the summand of the labelling with the dual classes on the edges whose
  orientation is reversed.

The surface with the opposite orientation has a cell decomposition with the same darts on the
same edges, met in the opposite order at every vertex.

* With the same positive darts, its state space is isomorphic to the dual of the state space,
  by an isomorphism that pairs the summand of a class of labellings with the summand of the
  same class only.
* Its state space is isomorphic to the dual of the state space, whatever orientation of the
  edges and first sides of the faces are chosen for it.

The other tests are values for the category of graded vector spaces of a finite group `G` with
any 3-cocycle, a spherical fusion category whose simple objects are the elements of `G`.

* The value: the dimension is the number of flat labellings of the edges by elements of `G`,
  those whose product along every face is trivial.
* The torus glued from a square: the flat labellings are the commuting pairs, 18 of the 36
  pairs for the symmetric group on three letters.
* The theta graph on the sphere: dimension `|G|`; labels chosen on the six darts without
  regard to the edges would give `|G|³`.
* A loop on the sphere: only the trivial label is flat, so the state space is a line, the sum
  of one line and of zero spaces.
-/

namespace StringNet

namespace SurfaceStateSpaceSanity

universe w v u t

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB
open scoped TensorProduct DirectSum

section Choices

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The Turaev–Viro state space of a surface is the state space of the cell decomposition
with which the string-net model is compared. -/
theorem surfaceStateSpace_eq_stateSpace :
    (surfaceStateSpace k C M o base : Type _) = stateSpace k C M o base :=
  rfl

open Classical in
/-- The choice of the representative of a class of labellings is harmless: for objects `X e`
isomorphic to the chosen objects of the classes `l e`, the state space of the surface labelled
by `X` is mapped isomorphically onto the summand of the class `l`. -/
theorem exists_linearMap_range_eq_of_iso (l : E → SimpleClass C) (X : E → C)
    (h : ∀ e, Nonempty (X e ≅ (l e).out)) :
    ∃ i : labelledStateSpace k M o base X →ₗ[k] surfaceStateSpace k C M o base,
      Function.Injective i ∧
        LinearMap.range i = LinearMap.range (DirectSum.lof k (E → SimpleClass C)
          (fun l => labelledStateSpace k M o base fun e => (l e).out) l) := by
  obtain ⟨T⟩ :=
    nonempty_linearEquiv_labelSpace_of_iso k (M := M) (o := o) (base := base.1) l X h
  have hinj : Function.Injective (DirectSum.lof k (E → SimpleClass C)
      (fun l => labelledStateSpace k M o base fun e => (l e).out) l) :=
    DirectSum.of_injective
      (β := fun l : E → SimpleClass C => labelledStateSpace k M o base fun e => (l e).out) l
  refine ⟨(DirectSum.lof k (E → SimpleClass C)
    (fun l => labelledStateSpace k M o base fun e => (l e).out) l) ∘ₗ T.toLinearMap,
    hinj.comp T.injective, ?_⟩
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range T)

open Classical in
/-- The choice of the first side of every face is harmless: the state spaces for two choices
of first sides are isomorphic, by an isomorphism that maps the summand of every class of
labellings to the summand of the same class. -/
theorem exists_linearEquiv_base (base' : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ T : surfaceStateSpace k C M o base ≃ₗ[k] surfaceStateSpace k C M o base',
      ∀ (l : E → SimpleClass C) (x : labelledStateSpace k M o base fun e => (l e).out),
        ∃ y, T (DirectSum.lof k (E → SimpleClass C)
            (fun l => labelledStateSpace k M o base fun e => (l e).out) l x) =
          DirectSum.lof k (E → SimpleClass C)
            (fun l => labelledStateSpace k M o base' fun e => (l e).out) l y :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  StringNet.exists_linearEquiv_stateSpace_base k M o base.2 base'.2

open Classical in
/-- The choice of the orientation of the edges is harmless, and reversing an edge replaces its
label by the dual class: the state spaces for two orientations are isomorphic, by an
isomorphism that maps the summand of a class `l` to the summand of the class that agrees with
`l` on the edges on which the orientations agree and is the dual class of `l e` on the edges
`e` on which they differ. -/
theorem exists_linearEquiv_orientation (o' : Orientation M) :
    ∃ T : surfaceStateSpace k C M o base ≃ₗ[k] surfaceStateSpace k C M o' base,
      ∀ (l : E → SimpleClass C) (x : labelledStateSpace k M o base fun e => (l e).out),
        ∃ y, T (DirectSum.lof k (E → SimpleClass C)
            (fun l => labelledStateSpace k M o base fun e => (l e).out) l x) =
          DirectSum.lof k (E → SimpleClass C)
            (fun l => labelledStateSpace k M o' base fun e => (l e).out)
            (fun e => if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e
              else SimpleClass.dual k (l e)) y :=
  StringNet.exists_linearEquiv_stateSpace_orientation k M o o' base.1

/-- The surface with the opposite orientation has a cell decomposition with the same darts,
the same vertices and the same edges: the darts at every vertex follow each other in the
opposite order. -/
theorem exists_rot_eq_inv :
    ∃ M' : CombinatorialMapB D V E F,
      M'.rot = M.rot⁻¹ ∧ M'.flip = M.flip ∧ M'.vert = M.vert ∧ M'.edge = M.edge :=
  ⟨M.mirror, rfl, rfl, rfl, rfl⟩

open Classical in
/-- The surface with the opposite orientation, labelling by labelling: for a cell decomposition
`M'` with the same darts on the same edges, in the opposite order at every vertex, and with
the same positive darts, the state space is isomorphic to the dual of the state space `H(N)`,
by an isomorphism that pairs the summand of a class of labellings with the summand of the
same class only. -/
theorem exists_linearEquiv_dual_of_rot_eq_inv {V' F' : Type t}
    (M' : CombinatorialMapB D V' E F') (hrot : M'.rot = M.rot⁻¹) (hflip : M'.flip = M.flip)
    (hedge : M'.edge = M.edge) (o' : Orientation M') (ho : o'.1 = o.1)
    (base' : {b : F' → D // ∀ f, M'.face (b f) = f}) :
    ∃ T : surfaceStateSpace k C M' o' base' ≃ₗ[k]
        Module.Dual k (surfaceStateSpace k C M o base),
      ∀ l l' : E → SimpleClass C, l ≠ l' →
        ∀ (x : labelledStateSpace k M' o' base' fun e => (l e).out)
          (y : labelledStateSpace k M o base fun e => (l' e).out),
          T (DirectSum.lof k (E → SimpleClass C)
              (fun l => labelledStateSpace k M' o' base' fun e => (l e).out) l x)
            (DirectSum.lof k (E → SimpleClass C)
              (fun l => labelledStateSpace k M o base fun e => (l e).out) l' y) = 0 :=
  StringNet.exists_linearEquiv_dual_stateSpace_mirror k C M o hrot hflip hedge o' ho base.2
    base'.2

/-- The surface with the opposite orientation: for a cell decomposition `M'` with the same
darts on the same edges, in the opposite order at every vertex, the state space is isomorphic
to the dual of the state space `H(N)`, for every orientation of the edges and all first sides
of the faces of `M'`. -/
theorem nonempty_linearEquiv_dual_of_rot_eq_inv {V' F' : Type t}
    (M' : CombinatorialMapB D V' E F') (hrot : M'.rot = M.rot⁻¹) (hflip : M'.flip = M.flip)
    (hedge : M'.edge = M.edge) (o' : Orientation M')
    (base' : {b : F' → D // ∀ f, M'.face (b f) = f}) :
    Nonempty (surfaceStateSpace k C M' o' base' ≃ₗ[k]
      Module.Dual k (surfaceStateSpace k C M o base)) := by
  obtain ⟨T₁, -⟩ := exists_linearEquiv_orientation k C M' o' base'
    ⟨o.1, fun d => by rw [hflip]; exact o.2 d⟩
  obtain ⟨T₂, -⟩ := exists_linearEquiv_dual_of_rot_eq_inv k C M o base M' hrot hflip hedge
    ⟨o.1, fun d => by rw [hflip]; exact o.2 d⟩ rfl base'
  exact ⟨T₁.trans T₂⟩

end Choices

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- For graded vector spaces of a finite group `G`, the dimension of the state space of a
surface is the number of flat labellings: the labellings of the edges by elements of `G`
whose product along every face, read counterclockwise and inverted on the sides that are not
positive, is trivial. -/
theorem finrank_surfaceStateSpace_vecG :
    Module.finrank k (surfaceStateSpace k (VecG k ω) M o base) =
      Nat.card {c : E → G // ∀ f, ((walk M (base.1 f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1} :=
  StringNet.finrank_stateSpace_vecG ω M o base.1

/-- The torus glued from a square: a labelling is a pair of elements of `G`, one for each of the
two edges, and it is flat when the two commute. So the state space of graded vector spaces of
`G` has a basis indexed by the commuting pairs. -/
theorem finrank_surfaceStateSpace_oneSquareTorus_vecG :
    Module.finrank k
        (surfaceStateSpace k (VecG k ω) oneSquareTorus oneSquareTorusOrientation
          ⟨fun _ => 0, by decide⟩) =
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} := by
  rw [finrank_surfaceStateSpace_vecG]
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
theorem finrank_surfaceStateSpace_oneSquareTorus_perm3 {k : Type u} [Field k]
    (ω : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) :
    Module.finrank k
        (surfaceStateSpace k (VecG k ω) oneSquareTorus oneSquareTorusOrientation
          ⟨fun _ => 0, by decide⟩) =
      18 := by
  rw [finrank_surfaceStateSpace_oneSquareTorus_vecG, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide

/-- The theta graph on the sphere: its three faces have two sides each, so a labelling is flat
when the three edges carry the same element, and the state space of graded vector spaces of `G`
has dimension the order of `G`. -/
theorem finrank_surfaceStateSpace_thetaSphere_vecG :
    Module.finrank k
        (surfaceStateSpace k (VecG k ω) thetaSphere thetaSphereOrientation
          ⟨![0, 1, 2], by decide⟩) =
      Nat.card G := by
  rw [finrank_surfaceStateSpace_vecG]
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

/-- A loop on the sphere bounds a disc on either side, so only the trivial label is flat: the
state space of graded vector spaces of any finite group is a line, the sum of the line of the
trivial label and of the zero spaces of the other labels. -/
theorem finrank_surfaceStateSpace_loopSphere_vecG :
    Module.finrank k
        (surfaceStateSpace k (VecG k ω) loopSphere loopSphereOrientation ⟨id, by decide⟩) =
      1 := by
  rw [finrank_surfaceStateSpace_vecG]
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
  exact Nat.card_eq_one_iff_exists.2
    ⟨⟨fun _ => 1, rfl⟩, fun c => Subtype.ext (funext fun i => by
      rw [Subsingleton.elim i 0]
      exact c.2)⟩

end VecG

end SurfaceStateSpaceSanity

end StringNet
