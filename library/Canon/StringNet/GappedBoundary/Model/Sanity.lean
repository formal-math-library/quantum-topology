import Canon.Lemmas.StringNet.GappedBoundary.GroundDimension
import Canon.Lemmas.StringNet.GappedBoundary.LoopResolution
import Canon.Lemmas.StringNet.GappedBoundary.LoopShift
import Canon.Lemmas.StringNet.GappedBoundary.OrthogonalTerms
import Canon.Lemmas.StringNet.GappedBoundary.Support
import Canon.StringNet.GappedBoundary.Model
import Canon.StringNet.GappedBoundary.Model.Space.Sanity

/-!
# Tests for the Levin–Wen model with a gapped boundary

* Vertex terms: a basis state is kept when the labels of the spin are those of the three edges, each
  on its own leg, and killed otherwise.
* Locality: a plaquette term is supported near its plaquette, a vertex term near the plaquettes on
  both sides of its edges. Operators supported near a plaquette are closed under sums and products,
  act locally, and commute when the plaquettes are far apart. On two tripods, an operator on a
  boundary edge or a boundary spin of one is not supported near a plaquette of the other.
* The Hamiltonian counts the terms that are not met.
* Resolutions: an edge beside a loop is resolved by a basis of morphisms and its dual basis, and
  every basis gives the same. The loop is the same for any other resolutions of the edges.
* Loops: a loop of the unit colour does nothing, isomorphic colours have equal loops, loops in one
  plaquette multiply by the fusion rules, loops in two plaquettes, adjacent or not, commute colour
  by colour, and so do a loop and a vertex term.
* Plaquette terms: they are commuting projectors, and on the vacuum the coefficient of a loop is one
  for the unit colour and zero for the other simple colours, that of `B_p` is `1 / D²`.
* Unstable spins: a loop, composed on either side with the vertex term of a vertex on its
  plaquette, is itself: it kills and never gives states whose spin there disagrees with its edges.
* The model: all terms are commuting projectors, and the ground space consists of the states that
  every term fixes. For unitary categories the terms are orthogonal projectors and the adjoint of a
  loop is the loop of the dual colour.
* The boundary of `C` itself: a boundary vertex is a bulk vertex, with the same corners.
* Labels in a group: a loop multiplies the label of an edge by its degree on the left, by the
  inverse on the right, or by both when its plaquette is on both sides. The disc cut by one edge has
  one ground state, the annulus cut by one edge has as many as the group has elements.
* A concrete model: vector spaces graded by the group of order two on their regular boundary, the
  toric code, on the tripod: `B_p` has vacuum coefficient `1 / 2` and is no identity, and the
  Hamiltonian has the eigenvalue `0`.
-/

noncomputable section

namespace StringNet.SurfaceLatticeModelSanity

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat SurfaceLattice
open BoundaryLattice (cornerSidesOf SidesMeetOf)
open SurfaceSpaceSanity (pureState siteMap_pureState)
open TensorCat.GappedBoundary
open scoped TensorProduct

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type} (L : SurfaceLattice V W E)

/-- A product with the vector zero at an edge is zero. -/
theorem pureState_eq_zero_of_edge {xE : E → SimpleClass C → k} {xW : W → SimpleClass M → k}
    {xV : ∀ v, L.BulkSite k C v} {xB : ∀ w, L.BoundarySite k C M w} (e : E) (h : xE e = 0) :
    pureState xE xW xV xB = 0 := by
  rw [pureState, MultilinearMap.map_coord_zero _ e h, TensorProduct.zero_tmul,
    TensorProduct.zero_tmul]
  rfl

/-- A product with the vector zero at a boundary edge is zero. -/
theorem pureState_eq_zero_of_boundaryEdge {xE : E → SimpleClass C → k}
    {xW : W → SimpleClass M → k}
    {xV : ∀ v, L.BulkSite k C v} {xB : ∀ w, L.BoundarySite k C M w} (w : W) (h : xW w = 0) :
    pureState xE xW xV xB = 0 := by
  rw [pureState, MultilinearMap.map_coord_zero _ w h, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul]
  rfl

/-- A product with the vector zero at a bulk vertex is zero. -/
theorem pureState_eq_zero_of_vertex {xE : E → SimpleClass C → k} {xW : W → SimpleClass M → k}
    {xV : ∀ v, L.BulkSite k C v} {xB : ∀ w, L.BoundarySite k C M w} (v : V) (h : xV v = 0) :
    pureState xE xW xV xB = 0 := by
  rw [pureState, MultilinearMap.map_coord_zero _ v h, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero]
  rfl

/-- A product with the vector zero at a boundary vertex is zero. -/
theorem pureState_eq_zero_of_boundaryVertex {xE : E → SimpleClass C → k}
    {xW : W → SimpleClass M → k} {xV : ∀ v, L.BulkSite k C v}
    {xB : ∀ w, L.BoundarySite k C M w} (w : W) (h : xB w = 0) :
    pureState xE xW xV xB = 0 := by
  rw [pureState, MultilinearMap.map_coord_zero _ w h, TensorProduct.tmul_zero,
    TensorProduct.tmul_zero]
  rfl

/-- A nonzero vector has a functional with value one. -/
theorem exists_dual_eq_one {A : Type*} [AddCommGroup A] [Module k A] {x : A} (hx : x ≠ 0) :
    ∃ f : A →ₗ[k] k, f x = 1 := by
  obtain ⟨f, hf⟩ := (LinearMap.toSpanSingleton k A x).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton (R := k) (M := A) hx)
  exact ⟨f, by simpa using LinearMap.congr_fun hf 1⟩

/-- A product of nonzero vectors is not zero. -/
theorem pureState_ne_zero [Fintype V] [Fintype W] [Fintype E] {xE : E → SimpleClass C → k}
    {xW : W → SimpleClass M → k} {xV : ∀ v, L.BulkSite k C v}
    {xB : ∀ w, L.BoundarySite k C M w} (hE : ∀ e, xE e ≠ 0) (hW : ∀ w, xW w ≠ 0)
    (hV : ∀ v, xV v ≠ 0) (hB : ∀ w, xB w ≠ 0) : pureState xE xW xV xB ≠ 0 := by
  choose φ hφ using fun e => exists_dual_eq_one (k := k) (hE e)
  choose ψ hψ using fun w => exists_dual_eq_one (k := k) (hW w)
  choose χ hχ using fun v => exists_dual_eq_one (k := k) (hV v)
  choose ξ hξ using fun w => exists_dual_eq_one (k := k) (hB w)
  intro h
  have h1 : mulFun (mulFun (piFun φ) (piFun ψ)) (mulFun (piFun χ) (piFun ξ))
      (pureState xE xW xV xB) = 1 := by
    simp [pureState, mulFun, piFun, hφ, hψ, hχ, hξ]
  rw [h] at h1
  exact zero_ne_one ((map_zero _).symm.trans h1)

open Classical in
/-- The labels of the edges in a basis state. -/
def labelled {I : Type*} (y : I) : I → k :=
  Pi.single y 1

section TwoTripods

/-- The plaquette of a side of two tripods. -/
def twoSide : Side (Bool × Fin 3) (Bool × Fin 3) → Bool × Fin 3
  | .inl ((i, e), b) => (i, if b then ![2, 2, 1] e else ![0, 1, 0] e)
  | .inr w => w

/-- Two discs, each with one bulk vertex joined to three boundary vertices. -/
def twoTripods : SurfaceLattice Bool (Bool × Fin 3) (Bool × Fin 3) where
  split _ := true
  leg i j := (i, j)
  boundarySplit w := ![true, false, false] w.2
  boundaryLeg w := (w.1, ![0, 2, 1] w.2)
  next := Equiv.prodCongr (Equiv.refl Bool) (finRotate 3)
  existsUnique_end := by unfold ExistsUnique; decide

/-- A plaquette of the first tripod. -/
def firstPlaquette : twoTripods.Plaquette :=
  twoTripods.plaquetteAt (.inr (false, 0))

/-- The plaquette of a side, as a function of the plaquette. -/
def plaquetteCode : twoTripods.Plaquette → Bool × Fin 3 :=
  Quot.lift twoSide fun s t ⟨c, hc⟩ => by
    have h : ∀ c, twoSide (twoTripods.cornerSides c).1 =
      twoSide (twoTripods.cornerSides c).2 := by
      decide
    simpa [show twoTripods.cornerSides c = (s, t) from hc] using h c

/-- The second tripod's vertex is away from the plaquettes of the first. -/
theorem not_onPlaquette_true : ¬ twoTripods.OnPlaquette firstPlaquette true := by
  rintro ⟨i, h⟩
  have h' := congrArg plaquetteCode h
  clear h
  revert h'
  revert i
  decide

/-- The second tripod's boundary vertices are away from the plaquettes of the first. -/
theorem not_boundaryOnPlaquette_true (j : Fin 3) :
    ¬ twoTripods.BoundaryOnPlaquette firstPlaquette (true, j) := by
  rintro ⟨b, h⟩
  have h' := congrArg plaquetteCode h
  clear h
  revert h'
  revert b j
  decide

variable [IsFusion k C] [IsLocallyFinite k M]

omit [IsFusion k C] [IsLocallyFinite k M] in
/-- Two operators differ in their products at a vector that one product keeps and the other
kills. -/
theorem eq_zero_of_commute {T A : Module.End k (twoTripods.Space k C M)} (hc : Commute T A)
    {ψ : twoTripods.Space k C M} (h₁ : T (A ψ) = ψ) (h₂ : A (T ψ) = 0) : ψ = 0 :=
  h₁.symm.trans ((LinearMap.congr_fun hc.eq ψ).trans h₂)

open Classical in
/-- The spins of the second tripod with labels of unit class and `m`. -/
def vacuumSpins (v : Bool) : twoTripods.BulkSite k C v :=
  Pi.single (M := fun t : Fin 3 → SimpleClass C =>
      bulkSpin k (twoTripods.split v) (t 0).out (t 1).out (t 2).out)
    (fun _ => SimpleClass.unit k C)
    (unitorSpin (twoTripods.split v) (unitOutIso (k := k)) (unitOutIso (k := k))
      (unitOutIso (k := k)))

open Classical in
/-- The spins at the boundary with labels of unit class and `m`. -/
def vacuumBoundarySpins (m : SimpleClass M) (w : Bool × Fin 3) :
    twoTripods.BoundarySite k C M w :=
  Pi.single (M := fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
      boundarySpin k (twoTripods.boundarySplit w) t.1.out t.2.1.out t.2.2.out)
    (SimpleClass.unit k C, m, m)
    (unitorBoundarySpin (k := k) m.out (twoTripods.boundarySplit w) (unitOutIso (k := k)))

omit [IsLocallyFinite k M] in
/-- The unitor is a nonzero spin. -/
theorem vacuumBoundarySpins_ne_zero (m : SimpleClass M) (w : Bool × Fin 3) :
    vacuumBoundarySpins (k := k) (C := C) m w ≠ 0 := by
  intro h
  have h0 := congrFun h (SimpleClass.unit k C, m, m)
  simp only [vacuumBoundarySpins, Pi.single_eq_same, Pi.zero_apply] at h0
  apply id_nonzero m.out
  generalize twoTripods.boundarySplit w = b at h0
  cases b
  · change (unitOutIso (k := k) (C := C)).hom ⊵ₗ m.out ≫ (λₗ[C] m.out).hom = 0 at h0
    have h1 := congrArg (fun t => (λₗ[C] m.out).inv ≫
      (unitOutIso (k := k) (C := C)).inv ⊵ₗ m.out ≫ t) h0
    simpa [← comp_actionHomLeft_assoc] using h1
  · change (λₗ[C] m.out).inv ≫ (unitOutIso (k := k) (C := C)).inv ⊵ₗ m.out = 0 at h0
    have h1 := congrArg (fun t => t ≫
      (unitOutIso (k := k) (C := C)).hom ⊵ₗ m.out ≫ (λₗ[C] m.out).hom) h0
    simpa [← comp_actionHomLeft_assoc] using h1

omit [IsLocallyFinite k M] in
/-- The unitor is a nonzero bulk spin. -/
theorem vacuumSpins_ne_zero (v : Bool) : vacuumSpins (k := k) (C := C) v ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ => SimpleClass.unit k C)
  simp only [vacuumSpins, Pi.single_eq_same, Pi.zero_apply] at h0
  change splitUnitor _ _ _ = 0 at h0
  apply id_nonzero (SimpleClass.unit k C).out
  have h1 := congrArg (fun t => t ≫ ((unitOutIso (k := k) (C := C)).hom ⊗ₘ
    (unitOutIso (k := k) (C := C)).hom) ≫ (λ_ (𝟙_ C)).hom ≫
    (unitOutIso (k := k) (C := C)).inv) h0
  simpa [splitUnitor, tensorHom_comp_tensorHom_assoc, Limits.zero_comp] using
    h1.trans Limits.zero_comp

omit [IsLocallyFinite k M] in
/-- Non-example: an operator on a boundary edge of one tripod is not supported near a plaquette
of the other. -/
theorem not_isSupportedNear_boundaryEdge {m₀ m₁ : SimpleClass M} (h : m₀ ≠ m₁) :
    ¬ twoTripods.IsSupportedNear k C M firstPlaquette
      (twoTripods.siteMap k C M 1 (Function.update 1 (true, 0) (relabel k m₁ m₀)) 1 1) := by
  classical
  intro hs
  have hc := hs.2.1 (true, 0) (not_boundaryOnPlaquette_true 0)
    (not_boundaryOnPlaquette_true _) (relabel k m₀ m₁)
  refine pureState_ne_zero twoTripods (k := k) (C := C) (M := M)
    (xE := fun _ => labelled (SimpleClass.unit k C))
    (xW := fun _ => labelled m₀) (xV := vacuumSpins) (xB := vacuumBoundarySpins m₀) ?_ ?_
    vacuumSpins_ne_zero (vacuumBoundarySpins_ne_zero m₀) ?_
  · exact fun _ he => (one_ne_zero : (1 : k) ≠ 0)
      (by simpa [labelled] using congrFun he (SimpleClass.unit k C))
  · exact fun _ he => (one_ne_zero : (1 : k) ≠ 0) (by simpa [labelled] using congrFun he m₀)
  · refine eq_zero_of_commute hc ?_ ?_
    · rw [siteMap_pureState, siteMap_pureState]
      congr 1
      funext u
      rcases eq_or_ne u (true, 0) with rfl | hu
      · simp [relabel, labelled]
      · simp only [Function.update, dif_neg hu]
        rfl
    · rw [siteMap_pureState, siteMap_pureState]
      refine pureState_eq_zero_of_boundaryEdge twoTripods (true, 0) ?_
      simp [relabel, labelled, h]

omit [IsLocallyFinite k M] in
/-- Non-example: an operator on a boundary spin of one tripod is not supported near a plaquette
of the other. -/
theorem not_isSupportedNear_boundarySpin {m₀ m₁ : SimpleClass M} (h : m₀ ≠ m₁) :
    ∃ A, ¬ twoTripods.IsSupportedNear k C M firstPlaquette
      (twoTripods.siteMap k C M 1 1 1 (Function.update 1 (true, 0) A)) := by
  classical
  have hne : ((SimpleClass.unit k C, m₀, m₀) :
      SimpleClass C × SimpleClass M × SimpleClass M) ≠
      (SimpleClass.unit k C, m₁, m₁) := by simp [h]
  obtain ⟨f, hf⟩ := exists_dual_eq_one (k := k)
    (vacuumBoundarySpins_ne_zero (k := k) (C := C) m₀ (true, 0))
  obtain ⟨g, hg⟩ := exists_dual_eq_one (k := k)
    (vacuumBoundarySpins_ne_zero (k := k) (C := C) m₁ (true, 0))
  let π : SimpleClass C × SimpleClass M × SimpleClass M →
      Module.End k (twoTripods.BoundarySite k C M (true, 0)) := fun t =>
    LinearMap.single k _ t ∘ₗ LinearMap.proj t
  have hπ : ∀ m, π (SimpleClass.unit k C, m, m) (vacuumBoundarySpins m (true, 0)) =
      vacuumBoundarySpins m (true, 0) := fun m => by
    simp [π, vacuumBoundarySpins]
  let A := g.smulRight (vacuumBoundarySpins (k := k) (C := C) m₀ (true, 0)) *
    π (SimpleClass.unit k C, m₁, m₁)
  let B := f.smulRight (vacuumBoundarySpins (k := k) (C := C) m₁ (true, 0)) *
    π (SimpleClass.unit k C, m₀, m₀)
  refine ⟨A, fun hs => ?_⟩
  have hc := hs.2.2.2 (true, 0) (not_boundaryOnPlaquette_true 0) B
  refine pureState_ne_zero twoTripods (k := k) (C := C) (M := M)
    (xE := fun _ => labelled (SimpleClass.unit k C))
    (xW := fun _ => labelled m₀) (xV := vacuumSpins) (xB := vacuumBoundarySpins m₀) ?_ ?_
    vacuumSpins_ne_zero (vacuumBoundarySpins_ne_zero m₀) ?_
  · exact fun _ he => (one_ne_zero : (1 : k) ≠ 0)
      (by simpa [labelled] using congrFun he (SimpleClass.unit k C))
  · exact fun _ he => (one_ne_zero : (1 : k) ≠ 0) (by simpa [labelled] using congrFun he m₀)
  · refine eq_zero_of_commute hc ?_ ?_
    rotate_left
    · rw [siteMap_pureState, siteMap_pureState]
      refine pureState_eq_zero_of_boundaryVertex twoTripods (true, 0) ?_
      simp [A, π, vacuumBoundarySpins, Ne.symm hne]
    · rw [siteMap_pureState, siteMap_pureState]
      congr 1
      funext u
      rcases eq_or_ne u (true, 0) with rfl | hu
      · simp only [Function.update_self, A, B, Module.End.mul_apply, LinearMap.smulRight_apply,
          hπ, hf, one_smul, hg]
      · simp only [Function.update, dif_neg hu]
        rfl

end TwoTripods

section Terms

/-- An operator on the whole space that does nothing is supported near every plaquette. -/
theorem isSupportedNear_one (p : L.Plaquette) : L.IsSupportedNear k C M p 1 :=
  ⟨fun _ _ _ _ => Commute.one_left _, fun _ _ _ _ => Commute.one_left _,
    fun _ _ _ => Commute.one_left _, fun _ _ _ => Commute.one_left _⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [IsModuleCategory k C M]
  [IsAlgClosed k] [IsSemisimple M] [Finite (SimpleClass M)]

open Classical in
/-- The term of a bulk vertex keeps a basis state whose spin at `v` has the labels of the three
edges at `v`, each on its own leg, and kills it otherwise. -/
theorem term_vertex_state (le : E → SimpleClass C) (xW : W → SimpleClass M → k)
    (xV : ∀ v, L.BulkSite k C v) (xB : ∀ w, L.BoundarySite k C M w) (v : V)
    (t : Fin 3 → SimpleClass C) (x : bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out)
    (hv : xV v = Pi.single t x) :
    L.term k C M (.inl v) (pureState (fun e => labelled (le e)) xW xV xB) =
      if t = (fun i => le (L.leg v i)) then pureState (fun e => labelled (le e)) xW xV xB
      else 0 := by
  have := L.finite_edge
  have := SimpleClass.finite_of_isFiniteAbelian k C
  cases nonempty_fintype E
  cases nonempty_fintype (SimpleClass C)
  change L.vertexTerm k C M v _ = _
  rw [vertexTerm, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_eq_single le]
  · rw [siteMap_pureState]
    split_ifs with ht
    · congr 1
      · funext e; simp [relabel, labelled]
      · funext u
        rcases eq_or_ne u v with rfl | hu
        · rw [Function.update_self, hv]; subst ht; simp
        · simp [Function.update_of_ne hu]
    · refine pureState_eq_zero_of_vertex L v ?_
      rw [Function.update_self, hv]
      simp [Ne.symm ht]
  · intro l _ hl
    obtain ⟨e, he⟩ := Function.ne_iff.1 hl
    rw [siteMap_pureState]
    exact pureState_eq_zero_of_edge L e (by simp [relabel, labelled, he])
  · simp

open Classical in
/-- The term of a boundary vertex keeps a basis state whose spin at `w` has the labels of the
bulk edge at `w`, of the boundary edge that comes into `w` and of the one that leaves it, and
kills it otherwise. -/
theorem term_boundaryVertex_state (le : E → SimpleClass C) (lw : W → SimpleClass M)
    (xV : ∀ v, L.BulkSite k C v) (xB : ∀ w, L.BoundarySite k C M w) (w : W)
    (a : SimpleClass C) (m n : SimpleClass M)
    (x : boundarySpin k (L.boundarySplit w) a.out m.out n.out) (hw : xB w = Pi.single (a, m, n) x) :
    L.term k C M (.inr (.inl w))
        (pureState (fun e => labelled (le e)) (fun u => labelled (lw u)) xV xB) =
      if (a, m, n) = (le (L.boundaryLeg w), lw (L.next.symm w), lw w) then
        pureState (fun e => labelled (le e)) (fun u => labelled (lw u)) xV xB
      else 0 := by
  have := L.finite_edge
  have := L.finite_boundaryVertex
  have := SimpleClass.finite_of_isFiniteAbelian k C
  cases nonempty_fintype E
  cases nonempty_fintype W
  cases nonempty_fintype (SimpleClass C)
  cases nonempty_fintype (SimpleClass M)
  change L.boundaryVertexTerm k C M w _ = _
  rw [boundaryVertexTerm, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    Finset.sum_eq_single (le, lw)]
  · rw [siteMap_pureState]
    split_ifs with ht
    · congr 1
      · funext e; simp [relabel, labelled]
      · funext u; simp [relabel, labelled]
      · funext u
        rcases eq_or_ne u w with rfl | hu
        · rw [Function.update_self, hw]
          obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using ht
          simp
        · simp [Function.update_of_ne hu]
    · refine pureState_eq_zero_of_boundaryVertex L w ?_
      rw [Function.update_self, hw]
      simp [Ne.symm ht]
  · intro l _ hl
    rw [siteMap_pureState]
    by_cases h : l.1 = le
    · obtain ⟨u, hu⟩ := Function.ne_iff.1 (fun h2 : l.2 = lw => hl (Prod.ext h h2))
      exact pureState_eq_zero_of_boundaryEdge L u (by simp [relabel, labelled, hu])
    · obtain ⟨e, he⟩ := Function.ne_iff.1 h
      exact pureState_eq_zero_of_edge L e (by simp [relabel, labelled, he])
  · simp

/-- A plaquette term is supported near its plaquette. -/
theorem isSupportedNear_term_plaquette (p : L.Plaquette) :
    L.IsSupportedNear k C M p (L.term k C M (.inr (.inr p))) := by
  have := L.finite_edge
  have := L.finite_boundaryVertex
  have := SimpleClass.finite_of_isFiniteAbelian k C
  exact isSupportedNear_plaquetteTerm p

/-- The term of a vertex is supported near the plaquettes on both sides of each of its edges. -/
theorem isSupportedNear_term_vertex (v : V) (i : Fin 3) (b : Bool) :
    L.IsSupportedNear k C M (L.plaquetteAt (.inl (L.leg v i, b))) (L.term k C M (.inl v)) := by
  have := L.finite_edge
  have := SimpleClass.finite_of_isFiniteAbelian k C
  refine isSupportedNear_vertexTerm (by_contra fun h => ?_)
  cases b
  exacts [(ne_of_not_onPlaquette h i).2 rfl, (ne_of_not_onPlaquette h i).1 rfl]

/-- The term of a boundary vertex is supported near the plaquettes on both sides of its bulk
edge. -/
theorem isSupportedNear_term_boundaryVertex (w : W) (b : Bool) :
    L.IsSupportedNear k C M (L.plaquetteAt (.inl (L.boundaryLeg w, b)))
      (L.term k C M (.inr (.inl w))) := by
  have := L.finite_edge
  have := L.finite_boundaryVertex
  have := SimpleClass.finite_of_isFiniteAbelian k C
  refine isSupportedNear_boundaryVertexTerm (by_contra fun h => ?_)
  cases b
  exacts [(ne_of_not_boundaryOnPlaquette h).2.1 rfl, (ne_of_not_boundaryOnPlaquette h).1 rfl]

/-- On a state that each term keeps or kills, the Hamiltonian counts the terms that kill it. -/
theorem hamiltonian_apply [Fintype (V ⊕ W ⊕ L.Plaquette)] (ψ : L.Space k C M)
    (c : V ⊕ W ⊕ L.Plaquette → k) (h : ∀ i, L.term k C M i ψ = c i • ψ) :
    L.hamiltonian k C M ψ = (∑ i, (1 - c i)) • ψ := by
  rw [hamiltonian, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by simp [h, sub_smul]

end Terms

section Resolution

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {T y : D}

/-- The sum over a basis of the morphisms `y ⟶ T` and its dual basis fixes these morphisms. -/
theorem comp_sum_dual {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I k (y ⟶ T))
    {P : I → (T ⟶ y)} (h : ∀ i j, b j ≫ P i = if j = i then 𝟙 y else 0) (f : y ⟶ T) :
    f ≫ ∑ i, P i ≫ b i = f := by
  conv_lhs => rw [← b.sum_repr f]
  conv_rhs => rw [← b.sum_repr f]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Linear.smul_comp, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, h, if_pos rfl, Category.id_comp]
  · exact fun i _ hi => by rw [← Category.assoc, h, if_neg (Ne.symm hi), Limits.zero_comp]
  · simp

variable [IsAlgClosed k] [IsLocallyFinite k D] [IsSemisimple D] [Simple y]

variable (T y) in
/-- **The dual basis exists.** A resolution consists of a basis of the morphisms from a simple
object and of the dual basis of the morphisms back. -/
theorem resolution_dual :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k (y ⟶ T)) (P : Fin n → (T ⟶ y)),
      resolution k T y = List.ofFn (fun i => (b i, P i)) ∧
        ∀ i j, b j ≫ P i = if j = i then 𝟙 y else 0 := by
  have := IsLocallyFinite.finite_hom (k := k) y T
  refine ⟨_, Module.finBasis k (y ⟶ T), _, rfl, fun i j => ?_⟩
  rw [comp_homToSimpleEquiv_symm, LinearMap.smulRight_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- **The basis does not matter.** Every basis of the morphisms from a simple object, with its dual
basis of the morphisms back, has the same sum of composites as the resolution. -/
theorem sum_resolution_eq {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I k (y ⟶ T))
    {P : I → (T ⟶ y)} (h : ∀ i j, b j ≫ P i = if j = i then 𝟙 y else 0) :
    ((resolution k T y).map fun r => r.2 ≫ r.1).sum = ∑ i, P i ≫ b i := by
  obtain ⟨n, c, Q, hr, hQ⟩ := resolution_dual (k := k) T y
  rw [hr, List.map_ofFn, List.sum_ofFn]
  calc ∑ i, Q i ≫ c i = (∑ i, Q i ≫ c i) ≫ ∑ i, P i ≫ b i := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, comp_sum_dual b h]
    _ = ∑ i, P i ≫ b i := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Category.assoc, (bijective_comp_simple k T y).1 (a₁ := (∑ i, Q i ≫ c i) ≫ P i)
          (a₂ := P i) (LinearMap.ext fun g => ?_)]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P i) (comp_sum_dual c hQ g))

end Resolution

section Plaquette

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M]
  [MonoidalLeftAction C M] [IsModuleCategory k C M] [IsSemisimple M]
  {V W E : Type*} {L : SurfaceLattice V W E} [Fintype V] [Fintype W] [Fintype E]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

omit [Fintype V] in
/-- Two loops in one plaquette are the loop of the product of their colours. -/
theorem plaquetteLoop_mul_tensor (p : L.Plaquette) (X Y : C) :
    L.plaquetteLoop k C M p X * L.plaquetteLoop k C M p Y =
      L.plaquetteLoop k C M p (X ⊗ Y) := by
  classical
  exact plaquetteLoop_mul p X Y

open Classical in
/-- A loop `X` in the plaquette `p`, the edges around it being resolved by any families `R` and `S`
in place of bases: the two ends of an edge get the two morphisms of one member. -/
def loopBy (p : L.Plaquette) (X : C)
    (R : ∀ (e : E) (y : SimpleClass C), Resolution (pulled (L.edgePos p e) X y.out))
    (S : ∀ (w : W) (m : SimpleClass M),
      Resolution (boundaryPulled (L.boundaryEdgePos p w) X m.out)) :
    Module.End k (L.Space k C M) :=
  ∑ l : (E → SimpleClass C) × (W → SimpleClass M), ∑ i : ∀ e, (R e (l.1 e)).index,
    ∑ j : ∀ w, (S w (l.2 w)).index,
      let y e := (R e (l.1 e)).idx (i e)
      let m w := (S w (l.2 w)).idx (j w)
      let r e := ((R e (l.1 e)).ι (i e), (R e (l.1 e)).π (i e))
      let r' w := ((S w (l.2 w)).ι (j w), (S w (l.2 w)).π (j w))
      L.siteMap k C M (fun e => relabel k (l.1 e) (y e)) (fun w => relabel k (l.2 w) (m w))
        (fun v => if L.OnPlaquette p v then
            LinearMap.single k _ (fun i => y (L.leg v i)) ∘ₗ
              bulkLoopMap k (L.split v) X _ _ _ (r (L.leg v 0)) (r (L.leg v 1)) (r (L.leg v 2)) ∘ₗ
              LinearMap.proj fun i => l.1 (L.leg v i)
          else 1)
        (fun w => if L.BoundaryOnPlaquette p w then
            LinearMap.single k _ (y (L.boundaryLeg w), m (L.next.symm w), m w) ∘ₗ
              boundaryLoopMap k (L.boundarySplit w) X _ _ _ (r (L.boundaryLeg w))
                (r' (L.next.symm w)) (r' w) ∘ₗ
              LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w)
          else 1)

omit [Fintype V] in
/-- **The bases do not matter.** A loop may be resolved by any families of morphisms from and to
simple objects whose composites add up to the identity, when the edges away from the plaquette keep
their labels. -/
theorem plaquetteLoop_eq_loopBy (p : L.Plaquette) (X : C)
    (R : ∀ (e : E) (y : SimpleClass C), Resolution (pulled (L.edgePos p e) X y.out))
    (S : ∀ (w : W) (m : SimpleClass M),
      Resolution (boundaryPulled (L.boundaryEdgePos p w) X m.out))
    (hR : ∀ e y, L.edgePos p e = .away → ∀ t, IsIdPair ((R e y).ι t, (R e y).π t))
    (hS : ∀ w m, L.boundaryEdgePos p w = false → ∀ t, IsIdPair ((S w m).ι t, (S w m).π t)) :
    L.plaquetteLoop k C M p X = loopBy p X R S := by
  classical
  exact plaquetteLoop_eq_sum_resolution X p R S hR hS

omit [Fintype V] in
/-- Loops of isomorphic colours are equal, whatever bases are chosen at their edges. -/
theorem plaquetteLoop_congr_test (p : L.Plaquette) {X Y : C} (u : X ≅ Y) :
    L.plaquetteLoop k C M p X = L.plaquetteLoop k C M p Y := by
  classical
  exact plaquetteLoop_congr p ⟨u⟩

omit [Fintype V] [Fintype W] [Fintype E] [Fintype (SimpleClass C)] in
/-- **A loop of the unit colour does nothing**, to a spin that it passes between the two legs of a
splitting vertex and to the other loops in its plaquette. -/
theorem unit_loop :
    (∀ {a b c : C} (φ : a ⟶ b ⊗ c), bulkLoopMap k true (𝟙_ C) .away .right .left (𝟙 a, 𝟙 a)
      ((whiskerLeftIso b (unitDualIso C) ≪≫ ρ_ b).inv,
        (whiskerLeftIso b (unitDualIso C) ≪≫ ρ_ b).hom)
      ((λ_ c).inv, (λ_ c).hom) φ = φ) ∧
    ∀ (p : L.Plaquette) (X : C), L.plaquetteLoop k C M p (𝟙_ C) * L.plaquetteLoop k C M p X =
      L.plaquetteLoop k C M p X := by
  refine ⟨fun {a b c} φ => ?_, fun p X => ?_⟩
  · change 𝟙 a ≫ (φ ≫ b ◁ ((λ_ c).inv ≫ pivotalCoevaluation (𝟙_ C) ▷ c ≫
      (α_ (unitDual C) (𝟙_ C) c).hom) ≫ (α_ b (unitDual C) (𝟙_ C ⊗ c)).inv) ≫
      ((b ◁ (unitDualIso C).hom ≫ (ρ_ b).hom) ⊗ₘ (λ_ c).hom) = φ
    have hcap : pivotalCoevaluation (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C := by
      rw [← pivotalCoevaluation_unit, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
        id_whiskerRight, Category.comp_id]
    rw [hcap, MonoidalCategory.tensorHom_def]
    calc
      _ = φ ⊗≫ b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ c ⊗≫ 𝟙 _ := by monoidal
      _ = φ := by rw [Iso.inv_hom_id]; monoidal
  · have := L.finite_edge
    have := L.finite_boundaryVertex
    have := SimpleClass.finite_of_isFiniteAbelian k C
    cases nonempty_fintype E
    cases nonempty_fintype W
    cases nonempty_fintype (SimpleClass C)
    exact (plaquetteLoop_mul_tensor p _ X).trans (plaquetteLoop_congr_test p (λ_ X))

omit [Fintype V] in
/-- **The fusion rules.** A loop of any colour is the sum of the loops of its simple constituents,
so that `B_p^a B_p^b` is the sum of the `B_p^c` with the multiplicities of `c` in `a ⊗ b`. -/
theorem plaquetteLoop_fusion (p : L.Plaquette) (a b : SimpleClass C) :
    L.plaquetteLoop k C M p a.out * L.plaquetteLoop k C M p b.out =
      ∑ c : SimpleClass C,
        Module.finrank k (c.out ⟶ a.out ⊗ b.out) • L.plaquetteLoop k C M p c.out := by
  classical
  rw [plaquetteLoop_mul_tensor, plaquetteLoop_eq_onePlaquette,
    colourOperator_onePlaquette_eq_sum p (fun _ => id) (fun _ => id), finsum_eq_sum_of_fintype]
  simp only [plaquetteLoop_eq_onePlaquette]

omit [Fintype V] in
/-- The plaquette term is a projector. -/
theorem isIdempotentElem_plaquetteTerm_test [IsSpherical C] [CharZero k] (p : L.Plaquette) :
    IsIdempotentElem (L.plaquetteTerm k C M p) := by
  classical
  exact isIdempotentElem_plaquetteTerm p

omit [Fintype V] in
/-- The plaquette terms commute with each other. -/
theorem commute_plaquetteTerm_test [IsSpherical C] (p q : L.Plaquette) :
    Commute (L.plaquetteTerm k C M p) (L.plaquetteTerm k C M q) := by
  classical
  exact commute_plaquetteTerm p q

omit [Fintype V] [Fintype W] [Fintype E] in
/-- When no plaquette is on both sides of an edge, every plaquette is on one side of some edge. -/
theorem exists_one_side
    (h : ∀ e, L.plaquetteAt (.inl (e, true)) ≠ L.plaquetteAt (.inl (e, false)))
    (p : L.Plaquette) : ∃ e, (L.edgePos p e).1 ≠ (L.edgePos p e).2 := by
  obtain ⟨⟨e, b⟩, rfl⟩ : ∃ s : E × Bool, L.plaquetteAt (.inl s) = p := by
    obtain ⟨s | w, rfl⟩ : ∃ s, L.plaquetteAt s = p := Quot.exists_rep p
    · exact ⟨s, rfl⟩
    · exact ⟨(L.boundaryLeg w, !L.boundarySplit w), Quot.sound ⟨.inr (w, !L.boundarySplit w), by
        simp [cornerSidesOf]⟩⟩
  refine ⟨e, ?_⟩
  cases b <;> simp [SurfaceLattice.edgePos, h, (h e).symm]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]
  [IsModuleCategory k C M] [IsSemisimple M] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- A loop whose colour is not the unit leaves no unit label on an edge that it runs along on one
side only. -/
theorem edgeResolution_unit_eq_nil {a : SimpleClass C} (ha : a ≠ SimpleClass.unit k C)
    {q : EdgeSides} (hq : q.1 ≠ q.2) :
    edgeResolution k a.out (SimpleClass.unit k C) (SimpleClass.unit k C) q = [] := by
  let u := (SimpleClass.unit k C).out
  have key : ∀ f : a.out ⟶ u, f = 0 := fun f => hom_eq_zero_of_ne k ha f
  have key' : ∀ f : u ⟶ a.out, f = 0 := fun f => hom_eq_zero_of_ne k (Ne.symm ha) f
  have hzero : ∀ {T : C}, Subsingleton (u ⟶ T) → resolution k T u = [] := fun hs => by
    have := hs
    simp [resolution, Module.finrank_zero_of_subsingleton, u]
  rcases q with ⟨_ | _, _ | _⟩
  all_goals first
    | exact absurd rfl hq
    | (refine hzero ⟨fun f g => ?_⟩
       have h : ∀ f : u ⟶ a.out ⊗ u, f = 0 := fun f => by
         have := key' (f ≫ (whiskerLeftIso a.out unitOutIso ≪≫ ρ_ a.out).hom)
         exact (cancel_mono _).1 (this.trans Limits.zero_comp.symm)
       rw [h f, h g])
    | (refine hzero ⟨fun f g => (tensorRightHomEquiv u a.out
        (a.outᘁ : C) u).symm.injective ?_⟩
       have h : ∀ f : u ⊗ a.out ⟶ u, f = 0 := fun f => by
         have := key ((whiskerRightIso unitOutIso a.out ≪≫ λ_ a.out).inv ≫ f)
         exact (cancel_epi _).1 (this.trans Limits.comp_zero.symm)
       rw [h ((tensorRightHomEquiv u a.out (a.outᘁ : C) u).symm f),
         h ((tensorRightHomEquiv u a.out (a.outᘁ : C) u).symm g)])

/-- The vacuum coefficient of a loop in a plaquette that is on one side only of some edge: one for
the unit colour, zero for the other simple colours, as these change the label of the edge. -/
theorem vacuumFun_plaquetteLoop [DecidableEq (SimpleClass C)] (p : L.Plaquette)
    (hp : ∃ e, (L.edgePos p e).1 ≠ (L.edgePos p e).2) (m₀ : SimpleClass M) (a : SimpleClass C) :
    vacuumFun k C L m₀ (L.plaquetteLoop k C M p a.out (vacuum k C L m₀)) =
      if a = SimpleClass.unit k C then 1 else 0 := by
  classical
  split_ifs with ha
  · subst ha
    rw [plaquetteLoop_unit_vacuum, vacuumFun_vacuum]
  · rw [plaquetteLoop_eq_sum]
    simp only [LinearMap.sum_apply, map_sum, vacuumFun_siteMap]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    obtain ⟨e, he⟩ := hp
    refine mul_eq_zero_of_left (mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ e) ?_) _) _
    obtain ⟨⟨⟨y, y'⟩, r⟩, hc⟩ : ∃ x, c e = x := ⟨_, rfl⟩
    by_cases h1 : y = SimpleClass.unit k C
    · by_cases h2 : y' = SimpleClass.unit k C
      · subst h1 h2
        exact absurd (edgeResolution_unit_eq_nil ha he) fun h0 => by
          have := r.isLt
          simp [h0] at this
      · simp [relabel, hc, Ne.symm h2]
    · simp [relabel, hc, h1]

/-- **The normalisation.** The vacuum coefficient of the plaquette term is the weight `1 / D²`
of the unit colour. -/
theorem vacuumFun_plaquetteTerm [IsSpherical C] [DecidableEq (SimpleClass C)] (p : L.Plaquette)
    (hp : ∃ e, (L.edgePos p e).1 ≠ (L.edgePos p e).2) (m₀ : SimpleClass M) :
    vacuumFun k C L m₀ (L.plaquetteTerm k C M p (vacuum k C L m₀)) =
      (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2)⁻¹ := by
  simp only [plaquetteTerm, finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, vacuumFun_plaquetteLoop p hp, smul_eq_mul]
  refine (congrArg _ ((Finset.sum_eq_single (SimpleClass.unit k C) ?_ ?_).trans ?_)).trans
    (mul_one _)
  · exact fun a _ ha => by simp [ha]
  · simp
  · rw [PivotalCategoryB.scalarDim_eq_of_iso k (unitOutIso (k := k))]
    simp [PivotalCategoryB.scalarDim_unit k (IsFusion.unit_end (k := k) (C := C))]

/-- A plaquette term is not zero when `D²` is not: the unit colour keeps the vacuum. -/
theorem plaquetteTerm_ne_zero [IsSpherical C] (p : L.Plaquette)
    (hp : ∃ e, (L.edgePos p e).1 ≠ (L.edgePos p e).2) (m₀ : SimpleClass M)
    (h : ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 ≠ 0) :
    L.plaquetteTerm k C M p ≠ 0 := by
  classical
  intro h0
  have h1 := vacuumFun_plaquetteTerm (k := k) (C := C) p hp m₀
  rw [h0, LinearMap.zero_apply, map_zero] at h1
  exact inv_ne_zero h h1.symm

/-- The term of every plaquette, also of one at the boundary, is present: it is not zero when
`D²` is not. -/
theorem term_plaquette_ne_zero [IsSpherical C] (p : L.Plaquette)
    (hp : ∃ e, (L.edgePos p e).1 ≠ (L.edgePos p e).2) (m₀ : SimpleClass M)
    (h : ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 ≠ 0) :
    L.term k C M (.inr (.inr p)) ≠ 0 :=
  plaquetteTerm_ne_zero p hp m₀ h

/-- The loop of a simple colour other than the unit differs from that of the unit colour. -/
theorem plaquetteLoop_ne_unit (p : L.Plaquette)
    (hp : ∃ e, (L.edgePos p e).1 ≠ (L.edgePos p e).2) (m₀ : SimpleClass M) {a : SimpleClass C}
    (ha : a ≠ SimpleClass.unit k C) :
    L.plaquetteLoop k C M p a.out ≠ L.plaquetteLoop k C M p (SimpleClass.unit k C).out := by
  classical
  intro h
  have h1 := vacuumFun_plaquetteLoop (k := k) p hp m₀ a
  rw [if_neg ha, h, vacuumFun_plaquetteLoop p hp, if_pos rfl] at h1
  exact one_ne_zero h1

open Classical in
omit [Fintype V] [Fintype W] [Fintype E] [Fintype (SimpleClass C)] in
/-- A loop `a` leaves no label `m` on a boundary edge that it runs along when `a ⊙ₗ m` has no
constituent `m`. -/
theorem relabel_mul_plaquetteLoop_mul_relabel (p : L.Plaquette) (w : W) (m : SimpleClass M)
    (a : C) (hw : L.boundaryEdgePos p w = true) (h : ∀ f : m.out ⟶ a ⊙ₗ m.out, f = 0) :
    L.siteMap k C M 1 (Function.update 1 w (relabel k m m)) 1 1 * L.plaquetteLoop k C M p a *
      L.siteMap k C M 1 (Function.update 1 w (relabel k m m)) 1 1 = 0 := by
  refine plaquetteLoop_induction p a (fun T =>
    L.siteMap k C M 1 (Function.update 1 w (relabel k m m)) 1 1 * T *
      L.siteMap k C M 1 (Function.update 1 w (relabel k m m)) 1 1 = 0) (by simp)
    (fun S T hS hT => by rw [mul_add, add_mul, hS, hT, add_zero]) fun c d => ?_
  rw [siteMap_mul, siteMap_mul]
  refine siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := w) ?_
  obtain ⟨⟨⟨y, y'⟩, r⟩, hd⟩ : ∃ x, d w = x := ⟨_, rfl⟩
  have hs : Subsingleton (m.out ⟶ a ⊙ₗ m.out) := subsingleton_of_forall_eq 0 h
  by_cases h1 : y = m
  · by_cases h2 : y' = m
    · subst h1
      subst h2
      have hnil : (boundaryEdgeResolution k a y' y' (L.boundaryEdgePos p w)).length = 0 := by
        rw [hw]
        simp [boundaryEdgeResolution, resolution, Module.finrank_zero_of_subsingleton]
        rfl
      exact absurd r.isLt (by simp [hnil])
    · simp [hd, relabel_mul, h2]
  · simp [hd, relabel_mul, Ne.symm h1]

open Classical in
/-- A loop acts on the boundary edges along it: the loop of an invertible colour that carries
the label `m₀` to others does not commute with keeping that label. -/
theorem not_commute_plaquetteLoop_relabel (p : L.Plaquette) (w : W) (m₀ : SimpleClass M)
    (a b : C) (hw : L.boundaryEdgePos p w = true) (hab : Nonempty (b ⊗ a ≅ 𝟙_ C))
    (h : ∀ f : m₀.out ⟶ a ⊙ₗ m₀.out, f = 0) :
    ¬ Commute (L.plaquetteLoop k C M p a)
      (L.siteMap k C M 1 (Function.update 1 w (relabel k m₀ m₀)) 1 1) := by
  intro hc
  obtain ⟨u⟩ := hab
  have hfix : L.siteMap k C M 1 (Function.update 1 w (relabel k m₀ m₀)) 1 1
      (vacuum k C L m₀) = vacuum k C L m₀ := by
    refine map_tprod_of_fixed (fun _ => rfl) (fun u => ?_) (fun _ => rfl) fun _ => rfl
    rcases eq_or_ne u w with rfl | hu
    · simp [relabel]
    · simp [hu]
  have h0 := LinearMap.congr_fun
    (relabel_mul_plaquetteLoop_mul_relabel (k := k) p w m₀ a hw h) (vacuum k C L m₀)
  rw [← hc.eq] at h0
  simp only [Module.End.mul_apply, hfix, LinearMap.zero_apply] at h0
  have h1 := congrArg (L.plaquetteLoop k C M p b) h0
  rw [← Module.End.mul_apply, plaquetteLoop_mul, plaquetteLoop_eq_matchOperator L p u,
    matchOperator_vacuum, map_zero] at h1
  exact zero_ne_one ((map_zero (vacuumFun k C L m₀)).symm.trans
    ((congrArg _ h1.symm).trans (vacuumFun_vacuum L m₀)))

/-- The plaquette term has the normalisation `1 / D²`: on some state the loop of the unit colour
has coefficient one, the other simple loops zero, and `B_p` has `1 / D²`. -/
theorem exists_value_plaquetteTerm [IsSpherical C] (p : L.Plaquette)
    (hp : ∃ e, (L.edgePos p e).1 ≠ (L.edgePos p e).2) (m₀ : SimpleClass M) :
    ∃ (φ : L.Space k C M →ₗ[k] k) (ψ : L.Space k C M), φ ψ = 1 ∧
      φ (L.plaquetteLoop k C M p (SimpleClass.unit k C).out ψ) = 1 ∧
      (∀ a, a ≠ SimpleClass.unit k C → φ (L.plaquetteLoop k C M p a.out ψ) = 0) ∧
      φ (L.plaquetteTerm k C M p ψ) =
        (∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2)⁻¹ := by
  classical
  refine ⟨vacuumFun k C L m₀, vacuum k C L m₀, vacuumFun_vacuum L m₀, ?_, fun a ha => ?_,
    vacuumFun_plaquetteTerm p hp m₀⟩
  · rw [vacuumFun_plaquetteLoop p hp, if_pos rfl]
  · rw [vacuumFun_plaquetteLoop p hp, if_neg ha]

section UnstableSpins

variable (p : L.Plaquette) (a : C)

omit [Fintype V] [Fintype W] in
/-- A loop kills and does not produce the states in which the spin of a bulk vertex on its
plaquette disagrees with the labels of the edges there. -/
theorem plaquetteLoop_unstable_bulk {v : V} (hv : L.OnPlaquette p v) :
    L.plaquetteLoop k C M p a * (1 - L.vertexTerm k C M v) = 0 ∧
      (1 - L.vertexTerm k C M v) * L.plaquetteLoop k C M p a = 0 := by
  classical
  rw [mul_sub, mul_one, plaquetteLoop_mul_vertexTerm p a hv, sub_mul, one_mul,
    vertexTerm_mul_plaquetteLoop p a hv, sub_self]
  exact ⟨rfl, rfl⟩

omit [Fintype V] in
/-- A loop kills and does not produce the states in which the spin of a boundary vertex on its
plaquette disagrees with the labels of the edges there. -/
theorem plaquetteLoop_unstable_boundary {w : W} (hw : L.BoundaryOnPlaquette p w) :
    L.plaquetteLoop k C M p a * (1 - L.boundaryVertexTerm k C M w) = 0 ∧
      (1 - L.boundaryVertexTerm k C M w) * L.plaquetteLoop k C M p a = 0 := by
  classical
  rw [mul_sub, mul_one, plaquetteLoop_mul_boundaryVertexTerm p a hw, sub_mul, one_mul,
    boundaryVertexTerm_mul_plaquetteLoop p a hw, sub_self]
  exact ⟨rfl, rfl⟩

end UnstableSpins

omit [Fintype V] in
/-- Loops of any colours in two plaquettes, adjacent or not, commute. -/
theorem commute_plaquetteLoop_test {p q : L.Plaquette} (h : p ≠ q) (X Y : C) :
    Commute (L.plaquetteLoop k C M p X) (L.plaquetteLoop k C M q Y) := by
  classical
  exact commute_plaquetteLoop h X Y

end Plaquette

section Support

variable {V W E : Type*} {L : SurfaceLattice V W E} {p : L.Plaquette}
  {T T' : Module.End k (L.Space k C M)}

/-- Products of operators supported near a plaquette are supported near it. -/
theorem isSupportedNear_mul (h : L.IsSupportedNear k C M p T)
    (h' : L.IsSupportedNear k C M p T') : L.IsSupportedNear k C M p (T * T') :=
  h.mul h'

/-- Sums and multiples of operators supported near a plaquette are supported near it. -/
theorem isSupportedNear_add_smul (h : L.IsSupportedNear k C M p T)
    (h' : L.IsSupportedNear k C M p T') (c : k) : L.IsSupportedNear k C M p (T + c • T') :=
  h.add (h'.smul c)

open Classical in
/-- **Support as a tensor factor.** An operator is supported near a plaquette exactly when it is an
operator on the edges and spins there tensored with the identity on the others: a combination of
products of site operators that are the identity away from the plaquette. -/
theorem isSupportedNear_iff_mem_span [Finite V] [Finite W] [Finite E] [Finite (SimpleClass C)]
    [Finite (SimpleClass M)] [∀ v, Module.Finite k (L.BulkSite k C v)]
    [∀ w, Module.Finite k (L.BoundarySite k C M w)] :
    L.IsSupportedNear k C M p T ↔ T ∈ Submodule.span k (L.localMaps p) := by
  refine ⟨fun h => h.mem_span_local, fun h => ?_⟩
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨fE, fW, fV, fB, hE, hW, hV, hB, rfl⟩ := h
    refine ⟨fun e he he' => commute_siteMap_edge (hE e ?_), fun w hw hw' =>
      commute_siteMap_boundaryEdge (hW w (not_or_intro hw hw')), fun v hv =>
      commute_siteMap_vertex (hV v hv), fun w hw => commute_siteMap_boundaryVertex (hB w hw)⟩
    rintro (⟨v, i, h, hv⟩ | ⟨w, h, hw⟩)
    exacts [he v i h hv, he' w h hw]
  | zero => exact isSupportedNear_zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.smul c

open Classical in
/-- Operators supported near two plaquettes with no edge or vertex near both commute. -/
theorem commute_of_far_apart [Finite V] [Finite W] [Finite E] [Finite (SimpleClass C)]
    [Finite (SimpleClass M)] [∀ v, Module.Finite k (L.BulkSite k C v)]
    [∀ w, Module.Finite k (L.BoundarySite k C M w)] {q : L.Plaquette}
    (h : L.IsSupportedNear k C M p T) (h' : L.IsSupportedNear k C M q T')
    (hE : ∀ e, L.EdgeNear p e → ¬ L.EdgeNear q e)
    (hW : ∀ w, L.BoundaryEdgeNear p w → ¬ L.BoundaryEdgeNear q w)
    (hV : ∀ v, L.OnPlaquette p v → ¬ L.OnPlaquette q v)
    (hB : ∀ w, L.BoundaryOnPlaquette p w → ¬ L.BoundaryOnPlaquette q w) : Commute T T' :=
  h.commute_of_disjoint h' hE hW hV hB

/-- A plaquette of the second tripod. -/
def secondPlaquette : twoTripods.Plaquette :=
  twoTripods.plaquetteAt (.inr (true, 0))

/-- No vertex and no edge is near plaquettes of both tripods. -/
theorem not_near_both :
    (∀ e, twoTripods.EdgeNear firstPlaquette e → ¬ twoTripods.EdgeNear secondPlaquette e) ∧
    (∀ w, twoTripods.BoundaryEdgeNear firstPlaquette w →
      ¬ twoTripods.BoundaryEdgeNear secondPlaquette w) ∧
    (∀ v, twoTripods.OnPlaquette firstPlaquette v → ¬ twoTripods.OnPlaquette secondPlaquette v) ∧
    ∀ w, twoTripods.BoundaryOnPlaquette firstPlaquette w →
      ¬ twoTripods.BoundaryOnPlaquette secondPlaquette w := by
  have hV : ∀ (b : Bool) v,
      twoTripods.OnPlaquette (twoTripods.plaquetteAt (.inr (b, 0))) v → v = b := by
    rintro b v ⟨i, h⟩
    have h' := congrArg plaquetteCode h
    clear h
    revert h' b v i
    decide
  have hB : ∀ (b : Bool) w,
      twoTripods.BoundaryOnPlaquette (twoTripods.plaquetteAt (.inr (b, 0))) w → w.1 = b := by
    rintro b w ⟨i, h⟩
    have h' := congrArg plaquetteCode h
    clear h
    revert h' b w i
    decide
  have hE : ∀ (b : Bool) e,
      twoTripods.EdgeNear (twoTripods.plaquetteAt (.inr (b, 0))) e → e.1 = b := by
    rintro b e (⟨v, i, he, hv⟩ | ⟨w, he, hw⟩) <;> subst he
    exacts [hV b v hv, hB b w hw]
  have hW : ∀ (b : Bool) w,
      twoTripods.BoundaryEdgeNear (twoTripods.plaquetteAt (.inr (b, 0))) w → w.1 = b := by
    rintro b w (h | h)
    exacts [hB b w h, (hB b (twoTripods.next w) h :)]
  exact ⟨fun e h h' => Bool.false_ne_true ((hE _ e h).symm.trans (hE _ e h')),
    fun w h h' => Bool.false_ne_true ((hW _ w h).symm.trans (hW _ w h')),
    fun v h h' => Bool.false_ne_true ((hV _ v h).symm.trans (hV _ v h')),
    fun w h h' => Bool.false_ne_true ((hB _ w h).symm.trans (hB _ w h'))⟩

open Classical in
/-- Example: operators supported near plaquettes of different tripods commute. -/
theorem commute_twoTripods [Finite (SimpleClass C)] [Finite (SimpleClass M)]
    [∀ v, Module.Finite k (twoTripods.BulkSite k C v)]
    [∀ w, Module.Finite k (twoTripods.BoundarySite k C M w)]
    {A B : Module.End k (twoTripods.Space k C M)}
    (h : twoTripods.IsSupportedNear k C M firstPlaquette A)
    (h' : twoTripods.IsSupportedNear k C M secondPlaquette B) : Commute A B :=
  commute_of_far_apart h h' not_near_both.1 not_near_both.2.1 not_near_both.2.2.1
    not_near_both.2.2.2

end Support

section Projectors

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M] [IsSemisimple M] {V W E : Type*} {L : SurfaceLattice V W E}
  [Fintype V] [Fintype W] [Fintype E] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

omit [Fintype V] in
/-- Every term is a projector and any two commute: the vertex terms with each other and with the
plaquette terms too. -/
theorem terms_commuting_projectors :
    (∀ i, IsIdempotentElem (L.term k C M i)) ∧
      ∀ i j, Commute (L.term k C M i) (L.term k C M j) := by
  classical
  exact ⟨isIdempotentElem_term, commute_term⟩

omit [CharZero k] [Fintype V] in
/-- The vertex terms commute with every loop, of any colour and in any plaquette. -/
theorem commute_vertex_plaquetteLoop (p : L.Plaquette) (X : C) :
    (∀ v, Commute (L.term k C M (.inl v)) (L.plaquetteLoop k C M p X)) ∧
      ∀ w, Commute (L.term k C M (.inr (.inl w))) (L.plaquetteLoop k C M p X) := by
  classical
  exact ⟨commute_vertexTerm_plaquetteLoop p X, commute_boundaryVertexTerm_plaquetteLoop p X⟩

end Projectors

section RegularBoundary

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] MonoidalCategory.selfLeftAction

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- On the boundary of `C` itself the spins of a boundary vertex are those of a bulk vertex whose
middle leg is the bulk edge. -/
theorem boundarySpin_self (x m n : C) :
    boundarySpin (M := C) k true x m n = bulkSpin k true m x n ∧
      boundarySpin (M := C) k false x m n = bulkSpin k false n x m :=
  ⟨rfl, rfl⟩

/-- There a loop is inserted at a boundary vertex as at a bulk one whose middle leg is the bulk
edge, the boundary edges having a plaquette on their left only. -/
theorem boundaryLoopMap_self [ActionLinear k C C] (s : C) (q : EdgeSides) (b₁ b₂ : Bool)
    {x m n x' m' n' : C} (r : (x' ⟶ pulled q s x) × (pulled q s x ⟶ x'))
    (r₁ : (m' ⟶ pulled (b₁, false) s m) × (pulled (b₁, false) s m ⟶ m'))
    (r₂ : (n' ⟶ pulled (b₂, false) s n) × (pulled (b₂, false) s n ⟶ n')) :
    (∀ φ : m ⟶ x ⊗ n, boundaryLoopMap (M := C) k true s q b₁ b₂ r r₁ r₂ φ =
        bulkLoopMap k true s (b₁, false) q (b₂, false) r₁ r r₂ φ) ∧
      ∀ φ : x ⊗ m ⟶ n, boundaryLoopMap (M := C) k false s q b₁ b₂ r r₁ r₂ φ =
        bulkLoopMap k false s (b₂, false) q (b₁, false) r₂ r r₁ φ := by
  obtain ⟨q₁, q₂⟩ := q
  constructor <;> cases q₁ <;> cases q₂ <;> cases b₁ <;> cases b₂ <;> intro φ <;> rfl

end RegularBoundary

section ToricCode

attribute [local instance] MonoidalCategory.selfLeftAction
attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion

/-- The vector spaces graded by the group of order two. -/
abbrev Toric : Type 1 := VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)

/-- The plaquette of a side of the tripod. -/
def tripodSide : Side (Fin 3) (Fin 3) → Fin 3
  | .inl (e, b) => if b then ![2, 2, 1] e else ![0, 1, 0] e
  | .inr w => w

/-- A disc with one bulk vertex joined to three boundary vertices. -/
def tripod : SurfaceLattice Unit (Fin 3) (Fin 3) where
  split _ := true
  leg _ := id
  boundarySplit := ![true, false, false]
  boundaryLeg := ![0, 2, 1]
  next := finRotate 3
  existsUnique_end := by unfold ExistsUnique; decide

/-- The two sides of an edge of the tripod are on different plaquettes. -/
theorem tripod_left_ne_right (e : Fin 3) :
    tripod.plaquetteAt (.inl (e, true)) ≠ tripod.plaquetteAt (.inl (e, false)) := fun h => by
  have hc : ∀ c, tripodSide (tripod.cornerSides c).1 = tripodSide (tripod.cornerSides c).2 := by
    decide
  have h' : tripodSide (.inl (e, true)) = tripodSide (.inl (e, false)) :=
    congrArg (Quot.lift tripodSide fun s t ⟨c, e⟩ => by
      simpa [show tripod.cornerSides c = (s, t) from e] using hc c) h
  clear h hc; revert e; decide

/-- The plaquette term of the toric code has vacuum coefficient `1 / 2`. -/
theorem vacuumFun_plaquetteTerm_toric (p : tripod.Plaquette) (m₀ : SimpleClass Toric) :
    vacuumFun ℂ Toric tripod m₀
      (tripod.plaquetteTerm ℂ Toric Toric p (vacuum ℂ Toric tripod m₀)) = 2⁻¹ := by
  classical
  let _ : Fintype (SimpleClass Toric) := Fintype.ofFinite _
  rw [vacuumFun_plaquetteTerm p (exists_one_side tripod_left_ne_right p),
    ← finsum_eq_sum_of_fintype, GappedBoundary.sum_scalarDim_sq_vecG]
  simp

/-- Non-example: the plaquette term of the toric code is not the identity. -/
theorem plaquetteTerm_toric_ne_one (p : tripod.Plaquette) :
    tripod.plaquetteTerm ℂ Toric Toric p ≠ 1 := by
  classical
  let m₀ := VecG.simpleClassEquiv ℂ
    (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) 1
  intro h
  have h1 := vacuumFun_plaquetteTerm_toric p m₀
  rw [h, Module.End.one_apply] at h1
  rw [vacuumFun_vacuum] at h1
  norm_num at h1

/-- Example: the toric code on the tripod has commuting projectors, the vertex terms among them,
and its Hamiltonian has the eigenvalue `0`: a state meets every constraint. -/
theorem toric_groundState :
    (∀ i, IsIdempotentElem (tripod.term ℂ Toric Toric i)) ∧
      (∀ i j, Commute (tripod.term ℂ Toric Toric i) (tripod.term ℂ Toric Toric j)) ∧
      Module.End.HasEigenvalue (tripod.hamiltonian ℂ Toric Toric) 0 := by
  classical
  obtain ⟨h1, h2, -, -, ⟨ψ, hψ, hfix⟩, -⟩ := GappedBoundary.latticeModel_vecG
    (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) Unit (Fin 3) (Fin 3) tripod
  refine ⟨h1, h2, Module.End.hasEigenvalue_of_hasEigenvector (x := ψ)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hψ⟩⟩
  let _ : Fintype (Unit ⊕ Fin 3 ⊕ tripod.Plaquette) := Fintype.ofFinite _
  rw [hamiltonian_apply tripod ψ (fun _ => 1) fun i => by rw [hfix i, one_smul]]
  simp

end ToricCode

section Graded

attribute [local instance] MonoidalCategory.selfLeftAction
attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion

variable {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)

/-- A disc cut by one edge between two boundary vertices. -/
def cutDisc : SurfaceLattice Empty (Fin 2) Unit where
  split v := v.elim
  leg v := v.elim
  boundarySplit := ![true, false]
  boundaryLeg _ := ()
  next := Equiv.swap 0 1
  existsUnique_end := by unfold ExistsUnique; decide

/-- An annulus cut by one edge from one boundary circle to the other. Its plaquette is on both sides
of the edge. -/
def cutAnnulus : SurfaceLattice Empty Bool Unit where
  split v := v.elim
  leg v := v.elim
  boundarySplit := id
  boundaryLeg _ := ()
  next := Equiv.refl Bool
  existsUnique_end := by unfold ExistsUnique; decide

/-- **Example: ground states.** With labels in a group `G` the disc has one ground state and the
annulus, whose plaquette is on both sides of an edge, as many as `G` has elements. -/
theorem finrank_ker_hamiltonian_cut :
    Module.finrank ℂ (LinearMap.ker (cutDisc.hamiltonian ℂ (VecG ℂ ω) (VecG ℂ ω))) = 1 ∧
      Module.finrank ℂ (LinearMap.ker (cutAnnulus.hamiltonian ℂ (VecG ℂ ω) (VecG ℂ ω))) =
        Nat.card G :=
  ⟨GappedBoundary.finrank_ker_hamiltonian_disc ω cutDisc rfl rfl,
    GappedBoundary.finrank_ker_hamiltonian_annulus ω cutAnnulus rfl rfl⟩

variable {V W E : Type*} [Fintype W] [Fintype E] (L : SurfaceLattice V W E) (p : L.Plaquette)

open Classical in
/-- The projector to the states with the labels `g` on the edges and `h` on the boundary edges. -/
def degreeProjector (g : E → G) (h : W → G) : Module.End ℂ (L.Space ℂ (VecG ℂ ω) (VecG ℂ ω)) :=
  L.siteMap ℂ (VecG ℂ ω) (VecG ℂ ω)
    (fun e => relabel ℂ (VecG.simpleClassEquiv ℂ ω (g e)) (VecG.simpleClassEquiv ℂ ω (g e)))
    (fun w => relabel ℂ (VecG.simpleClassEquiv ℂ ω (h w)) (VecG.simpleClassEquiv ℂ ω (h w))) 1 1

/-- **A loop shifts the labels.** With labels in a group a loop `x` turns the label `g` of an edge
into `x g` when its plaquette is on the left, into `g x⁻¹` when it is on the right and into
`x g x⁻¹` when it is on both sides, and the label `h` of a boundary edge at it into `x h`. -/
theorem loop_shift (x : G) {g g' : E → G} {h h' : W → G}
    (hne : degreeProjector ω L g' h' *
      L.plaquetteLoop ℂ (VecG ℂ ω) (VecG ℂ ω) p (VecG.simpleClassEquiv ℂ ω x).out *
      degreeProjector ω L g h ≠ 0) :
    (∀ e, g' e = (if (L.edgePos p e).1 then x else 1) * g e *
        if (L.edgePos p e).2 then x⁻¹ else 1) ∧
      ∀ w, h' w = (if L.boundaryEdgePos p w then x else 1) * h w := by
  obtain ⟨h₁, h₂⟩ := GappedBoundary.eq_of_relabel_plaquetteLoop_relabel_ne_zero L p x g g' h h' hne
  refine ⟨fun e => ?_, fun w => ?_⟩
  · obtain ⟨a, b, c, d⟩ := h₁ e
    rcases hq : L.edgePos p e with ⟨_ | _, _ | _⟩
    · simpa using d hq
    · simpa using b hq
    · simpa using a hq
    · simpa [mul_assoc] using c hq
  · obtain ⟨a, b⟩ := h₂ w
    cases hq : L.boundaryEdgePos p w
    · simpa using b hq
    · simpa using a hq

/-- A loop of any degree does not kill the vacuum. -/
theorem loop_vacuum_ne_zero [Fintype V] (m₀ : SimpleClass (VecG ℂ ω)) (x : G) :
    L.plaquetteLoop ℂ (VecG ℂ ω) (VecG ℂ ω) p (VecG.simpleClassEquiv ℂ ω x).out
      (vacuum ℂ (VecG ℂ ω) L m₀) ≠ 0 :=
  GappedBoundary.plaquetteLoop_vacuum_ne_zero L p m₀ x

end Graded

section Unitary

open scoped InnerProductSpace ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [IsSpherical C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂}
  [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsCStarModuleCategory C M] [IsSemisimple M] [Finite (SimpleClass M)]
  (hdim : ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ C))
  (hM : IsIndecomposableModuleCategory C M) {V W E : Type*} (L : SurfaceLattice V W E)

include hdim hM

/-- **The source's setting.** For a unitary fusion category and an indecomposable unitary module
category the terms of the model are orthogonal projectors of its Hilbert space. -/
theorem isSymmetricProjection_term_test (i : V ⊕ W ⊕ L.Plaquette) :
    (L.term ℂ C M i).IsSymmetricProjection :=
  isSymmetricProjection_term hdim hM L i

/-- There the adjoint of a loop is the loop of the dual colour: the product of two morphisms has the
normalisation for which the loops act by plain morphisms. -/
theorem inner_plaquetteLoop (p : L.Plaquette) (i : SimpleClass C) (φ ψ : L.Space ℂ C M) :
    ⟪L.plaquetteLoop ℂ C M p i.out φ, ψ⟫_ℂ = ⟪φ, L.plaquetteLoop ℂ C M p (i.outᘁ : C) ψ⟫_ℂ := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass M)
  have hpos := scalarDim_pos_of_dim_eq hdim
  obtain ⟨Θ, hΘ⟩ := exists_moduleTrace_pos hpos hM
  obtain ⟨r, hr₀, hs⟩ := hdim i.out i.simple_out
  obtain ⟨μ, hμ₀, hμ, hμ'⟩ := exists_dagger_pivotalCoevaluation i.out hr₀.ne' hs
  exact isAdjoint_plaquetteLoop p i.out
    (fun i => by rw [regularModuleTrace_id, Complex.norm_of_nonneg' (hpos i).le])
    (FurtherNotions.GappedBoundary.exists_tr_id_eq_mul_sqrt hpos hM fun m => hΘ m.out inferInstance)
    hμ₀ (isRightTrace_regularModuleTrace ℂ C) hμ hμ' φ ψ

end Unitary

section Ground

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M] [IsSemisimple M] [Finite (SimpleClass M)]
  {V W E : Type*} {L : SurfaceLattice V W E}

/-- The ground space consists of the states that every term fixes. -/
theorem mem_ker_hamiltonian (ψ : L.Space k C M) :
    ψ ∈ LinearMap.ker (L.hamiltonian k C M) ↔ ∀ i, L.term k C M i ψ = ψ :=
  mem_ker_hamiltonian_iff ψ

end Ground

end StringNet.SurfaceLatticeModelSanity

end
