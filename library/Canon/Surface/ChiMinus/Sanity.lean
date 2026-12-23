/-
Tests for the complexity `χ₋` of a compact orientable surface.
-/
import Canon.Surface.ChiMinus
import Canon.Surface.Basic.Sanity
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.AlgebraicTopology.BettiNumber.Sanity
import Canon.Lemmas.Checks.SurfaceCurves.ChiMinus
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for `Surface.HasChiMinus`

The first part computes the contribution `Surface.chiMinusOfType g n` of one component: it is
`max (-χ) 0` for `χ = 2 - 2 g - n`, it vanishes exactly for spheres, discs, annuli and tori, and
it takes the expected values on the pair of pants, the one-holed torus and the closed surfaces.

The second part tests `Surface.HasChiMinus`: a connected surface of type `(g, n)` has complexity
`max (2 g + n - 2) 0` and nothing else gives a connected surface a complexity; the sphere, the
torus and the closed disc have complexity `0` and the closed surface of genus `g ≥ 1` has
complexity `2 g - 2`; the complexity is additive under disjoint union, so a sphere next to a
surface of genus two leaves the complexity at `2` (whereas `-χ` of the union is `0`), `m`
parallel copies have `m` times the complexity, and the complexities of the open and closed parts
of a partition add up; the empty
surface has complexity `0` and no other; the relation is invariant under homeomorphism; a space
with a complexity is compact, so the plane has none.

The third part shows that a space has at most one complexity (`hasChiMinus_unique`), so the
values above are the only ones.

The fourth part treats surfaces with boundary: the annulus has complexity `0`, the pair of pants
and the one-holed torus have complexity `1`, a closed surface of genus `g` minus an open disc has
complexity `max (2 g - 1) 0`, the disc with `k` holes has complexity `max (k - 1) 0`, and every
type `(g, n)` is realised inside the closed surface of genus `g` with complexity
`max (2 g + n - 2) 0`.

The last part links the closed formula `2 g + n - 2` with the Euler characteristic of singular
homology: a compact oriented surface has the sum of `max (-χ) 0` over its connected components as
its complexity and no other number (`hasChiMinus_iff_sum_components`); the sphere, the closed disc
and the annulus `S¹ × [0, 1]` are examples.
-/

namespace Surface.ChiMinusSanity

open Metric

/-! ### The contribution of one component -/

/-- Value.  A sphere contributes nothing (`-χ = -2`). -/
theorem chiMinusOfType_sphere : chiMinusOfType 0 0 = 0 := by decide

/-- Value.  A disc contributes nothing (`-χ = -1`). -/
theorem chiMinusOfType_disc : chiMinusOfType 0 1 = 0 := by decide

/-- Value.  An annulus contributes nothing (`-χ = 0`). -/
theorem chiMinusOfType_annulus : chiMinusOfType 0 2 = 0 := by decide

/-- Value.  A torus contributes nothing (`-χ = 0`). -/
theorem chiMinusOfType_torus : chiMinusOfType 1 0 = 0 := by decide

/-- Value.  A pair of pants contributes `1`. -/
theorem chiMinusOfType_pants : chiMinusOfType 0 3 = 1 := by decide

/-- Value.  A torus with one hole contributes `1`. -/
theorem chiMinusOfType_oneHoledTorus : chiMinusOfType 1 1 = 1 := by decide

/-- Value.  A closed surface of genus two contributes `2`. -/
theorem chiMinusOfType_genus_two : chiMinusOfType 2 0 = 2 := by decide

/-- Value.  A closed surface of genus three contributes `4`. -/
theorem chiMinusOfType_genus_three : chiMinusOfType 3 0 = 4 := by decide

/-- Value.  A surface of genus two with three boundary circles contributes `5`. -/
theorem chiMinusOfType_two_three : chiMinusOfType 2 3 = 5 := by decide

/-- Property.  The contribution of a component of genus `g` with `n` boundary circles is
`max (-χ) 0`, where `χ = 2 - 2 g - n` is its Euler characteristic. -/
theorem cast_chiMinusOfType (g n : ℕ) :
    (chiMinusOfType g n : ℤ) = max (-(2 - 2 * (g : ℤ) - (n : ℤ))) 0 := by
  unfold chiMinusOfType
  omega

/-- Property.  The components that contribute nothing are the sphere, the disc, the annulus and
the torus. -/
theorem chiMinusOfType_eq_zero_iff (g n : ℕ) :
    chiMinusOfType g n = 0 ↔ (g = 0 ∧ n ≤ 2) ∨ (g = 1 ∧ n = 0) := by
  unfold chiMinusOfType
  omega

/-- Property.  A closed surface of genus `g ≥ 1` contributes `2 g - 2`. -/
theorem chiMinusOfType_closed (g : ℕ) : chiMinusOfType g 0 = 2 * g - 2 := by
  unfold chiMinusOfType
  omega

/-- Value.  A surface of genus `g` with one boundary circle, such as a Seifert surface of genus
`g` of a knot, contributes `max (2 g - 1) 0`. -/
theorem cast_chiMinusOfType_one (g : ℕ) :
    (chiMinusOfType g 1 : ℤ) = max (2 * (g : ℤ) - 1) 0 := by
  unfold chiMinusOfType
  omega

/-- Property.  Each further boundary circle of a surface of positive genus raises the
contribution by one. -/
theorem chiMinusOfType_succ (g n : ℕ) (hg : 1 ≤ g) :
    chiMinusOfType g (n + 1) = chiMinusOfType g n + 1 := by
  unfold chiMinusOfType
  omega

/-! ### Connected surfaces -/

/-- Property.  A connected surface of genus `g` with `n` boundary circles has complexity
`max (2 g + n - 2) 0`: it is its own single piece. -/
theorem hasChiMinus_of_isOfType {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : HasChiMinus S (chiMinusOfType g n) := by
  refine ⟨1, fun _ => Set.univ, fun _ => g, fun _ => n, fun _ => isOpen_univ, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · exact Set.iUnion_const _
  · intro j
    exact h.of_homeomorph (Homeomorph.Set.univ S).symm
  · simp

/-- In a finite cover of a space by pairwise disjoint open sets every member is closed. -/
theorem isClosed_of_disjoint_open_cover {S : Type*} [TopologicalSpace S] {k : ℕ}
    (C : Fin k → Set S) (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j))) (hcover : ⋃ j, C j = Set.univ)
    (j : Fin k) : IsClosed (C j) := by
  have hcompl : (C j)ᶜ = ⋃ i ∈ {i | i ≠ j}, C i := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
      exact ⟨i, fun h => hx (h ▸ hi), hi⟩
    · rintro ⟨i, hij, hi⟩ hx
      exact Set.disjoint_left.1 (hdisj hij) hi hx
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_biUnion fun i _ => hopen i

/-- Property.  On a connected space the relation gives back the closed formula: the complexities
of a connected space are the numbers `max (2 g + n - 2) 0` for the types `(g, n)` it has. -/
theorem hasChiMinus_iff_of_connectedSpace {S : Type*} [TopologicalSpace S] [ConnectedSpace S]
    (c : ℕ) : HasChiMinus S c ↔ ∃ g n : ℕ, IsOfType S g n 0 ∧ c = chiMinusOfType g n := by
  constructor
  · rintro ⟨k, C, g, n, hopen, hdisj, hcover, htype, hc⟩
    have huniv : ∀ j, C j = Set.univ := by
      intro j
      have hclosed : IsClosed (C j) := isClosed_of_disjoint_open_cover C hopen hdisj hcover j
      obtain ⟨x⟩ := (htype j).nonempty
      exact IsClopen.eq_univ ⟨hclosed, hopen j⟩ ⟨x, x.2⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨j, -⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
    have hall : ∀ i, i = j := by
      intro i
      by_contra hij
      have hd : Disjoint (C i) (C j) := hdisj hij
      rw [huniv i, huniv j] at hd
      exact Set.disjoint_left.1 hd (Set.mem_univ x) (Set.mem_univ x)
    refine ⟨g j, n j, ?_, ?_⟩
    · have h := htype j
      rw [huniv j] at h
      exact h.of_homeomorph (Homeomorph.Set.univ S)
    · rw [hc]
      exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => absurd (hall i) hi
  · rintro ⟨g, n, h, rfl⟩
    exact hasChiMinus_of_isOfType h

/-- Value.  A connected surface of genus `g` with one boundary circle has complexity
`max (2 g - 1) 0`; a Seifert surface of genus `g` of a knot is of this kind. -/
theorem hasChiMinus_of_isOfType_one {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 1 0) : HasChiMinus S (2 * g - 1) := by
  have h1 := hasChiMinus_of_isOfType h
  have h2 : chiMinusOfType g 1 = 2 * g - 1 := by
    unfold chiMinusOfType
    omega
  rwa [h2] at h1

/-- Example.  The unit sphere of `ℝ³` has complexity `0`. -/
theorem hasChiMinus_sphere : HasChiMinus ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} 0 :=
  hasChiMinus_of_isOfType BasicSanity.isOfType_unit_vectors.1

/-- Example.  The torus has complexity `0`. -/
theorem hasChiMinus_torus : HasChiMinus (Circle × Circle) 0 :=
  hasChiMinus_of_isOfType BasicSanity.isOfType_torus

/-- Example.  The closed unit disc of the complex plane has complexity `0`. -/
theorem hasChiMinus_closedDisc : HasChiMinus ↥{z : ℂ | ‖z‖ ≤ 1} 0 := by
  have hset : closedBall (0 : ℂ) 1 = {z : ℂ | ‖z‖ ≤ 1} := by
    ext z
    simp
  exact hasChiMinus_of_isOfType
    (BasicSanity.isOfType_closedDisc_complex.of_homeomorph (Homeomorph.setCongr hset))

/-- Example.  The closed surface of genus `g` has complexity `2 g - 2`, which is `-χ` for
`g ≥ 1` and `0` for the sphere. -/
theorem hasChiMinus_standard (g : ℕ) : HasChiMinus (standard g) (2 * g - 2) := by
  have h := hasChiMinus_of_isOfType (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g)))
  rwa [chiMinusOfType_closed] at h

/-- Value.  The closed surface of genus two has complexity `2`. -/
theorem hasChiMinus_standard_two : HasChiMinus (standard 2) 2 :=
  hasChiMinus_standard 2

/-- Value.  The closed surface of genus three has complexity `4`. -/
theorem hasChiMinus_standard_three : HasChiMinus (standard 3) 4 :=
  hasChiMinus_standard 3

/-! ### The empty surface -/

/-- Example.  The empty surface has complexity `0`: it has no pieces. -/
theorem hasChiMinus_of_isEmpty (S : Type*) [TopologicalSpace S] [IsEmpty S] :
    HasChiMinus S 0 := by
  refine ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun i => i.elim0, ?_, fun j => j.elim0, ?_⟩
  · exact Set.ext fun x => isEmptyElim x
  · simp

/-- Example.  The empty subset of any space has complexity `0`. -/
theorem hasChiMinus_empty_set (X : Type*) [TopologicalSpace X] :
    HasChiMinus (∅ : Set X) 0 :=
  hasChiMinus_of_isEmpty _

/-- Value.  The only complexity of the empty surface is `0`: every piece of a decomposition is
a nonempty surface. -/
theorem eq_zero_of_hasChiMinus_of_isEmpty {S : Type*} [TopologicalSpace S] [IsEmpty S] {c : ℕ}
    (h : HasChiMinus S c) : c = 0 := by
  obtain ⟨k, C, g, n, -, -, -, htype, hc⟩ := h
  rw [hc]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨x⟩ := (htype j).nonempty
  exact isEmptyElim (x : S)

/-! ### Invariance, disjoint unions, compactness -/

/-- Property.  The complexity is invariant under homeomorphism. -/
theorem hasChiMinus_of_homeomorph {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) {c : ℕ} (h : HasChiMinus S c) : HasChiMinus T c := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, hc⟩ := h
  refine ⟨k, fun j => e '' C j, g, n, fun j => e.isOpenMap _ (hopen j), ?_, ?_, ?_, hc⟩
  · intro i j hij
    exact (Set.disjoint_image_iff e.injective).2 (hdisj hij)
  · rw [← Set.image_iUnion, hcover, Set.image_univ_of_surjective e.surjective]
  · intro j
    exact (htype j).of_homeomorph (e.image (C j))

/-- Property.  Homeomorphic spaces have the same complexities. -/
theorem hasChiMinus_congr {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) (c : ℕ) : HasChiMinus S c ↔ HasChiMinus T c :=
  ⟨hasChiMinus_of_homeomorph e, hasChiMinus_of_homeomorph e.symm⟩

/-- Property.  The complexity is additive under disjoint union. -/
theorem hasChiMinus_sum {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {c d : ℕ}
    (hS : HasChiMinus S c) (hT : HasChiMinus T d) : HasChiMinus (S ⊕ T) (c + d) := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, hc⟩ := hS
  obtain ⟨k', C', g', n', hopen', hdisj', hcover', htype', hc'⟩ := hT
  refine ⟨k + k', Fin.addCases (fun j => Sum.inl '' C j) (fun j => Sum.inr '' C' j),
    Fin.addCases g g', Fin.addCases n n', ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left]
      exact isOpenMap_inl _ (hopen i)
    · simp only [Fin.addCases_right]
      exact isOpenMap_inr _ (hopen' i)
  · intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;> intro hij
    · simp only [Fin.addCases_left]
      have hab : a ≠ b := fun h => hij (h ▸ rfl)
      exact (Set.disjoint_image_iff Sum.inl_injective).2 (hdisj hab)
    · simp only [Fin.addCases_left, Fin.addCases_right]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
      exact Sum.inr_ne_inl hy
    · simp only [Fin.addCases_left, Fin.addCases_right]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
      exact Sum.inl_ne_inr hy
    · simp only [Fin.addCases_right]
      have hab : a ≠ b := fun h => hij (h ▸ rfl)
      exact (Set.disjoint_image_iff Sum.inr_injective).2 (hdisj' hab)
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    rcases x with x | x
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
      exact ⟨Fin.castAdd k' j, by rw [Fin.addCases_left]; exact ⟨x, hj, rfl⟩⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover'.symm ▸ Set.mem_univ x)
      exact ⟨Fin.natAdd k j, by rw [Fin.addCases_right]; exact ⟨x, hj, rfl⟩⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left]
      have he : (Fin.addCases (fun j => Sum.inl '' C j) (fun j => Sum.inr '' C' j)
          (Fin.castAdd k' i) : Set (S ⊕ T)) = Sum.inl '' C i := Fin.addCases_left i
      exact (htype i).of_homeomorph ((Topology.IsEmbedding.inl.homeomorphImage (C i)).trans
        (Homeomorph.setCongr he.symm))
    · simp only [Fin.addCases_right]
      have he : (Fin.addCases (fun j => Sum.inl '' C j) (fun j => Sum.inr '' C' j)
          (Fin.natAdd k i) : Set (S ⊕ T)) = Sum.inr '' C' i := Fin.addCases_right i
      exact (htype' i).of_homeomorph ((Topology.IsEmbedding.inr.homeomorphImage (C' i)).trans
        (Homeomorph.setCongr he.symm))
  · rw [Fin.sum_univ_add, hc, hc']
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- Property.  The pieces may be indexed by any finite type: a space cut into finitely many
disjoint open pieces `C i` of types `(g i, n i)` has complexity `∑ max (2 (g i) + n i - 2) 0`. -/
theorem hasChiMinus_of_fintype {S ι : Type*} [TopologicalSpace S] [Fintype ι] (C : ι → Set S)
    (g n : ι → ℕ) (hopen : ∀ i, IsOpen (C i))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ i, C i = Set.univ)
    (htype : ∀ i, IsOfType (C i) (g i) (n i) 0) :
    HasChiMinus S (∑ i, chiMinusOfType (g i) (n i)) := by
  refine ⟨Fintype.card ι, fun j => C ((Fintype.equivFin ι).symm j),
    fun j => g ((Fintype.equivFin ι).symm j), fun j => n ((Fintype.equivFin ι).symm j),
    fun j => hopen _, fun i j hij => hdisj fun h => hij ((Fintype.equivFin ι).symm.injective h),
    ?_, fun j => htype _, ?_⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin ι i, by rwa [Equiv.symm_apply_apply]⟩
  · exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => chiMinusOfType (g i) (n i)).symm

/-- Property.  Parallel copies multiply the complexity: the product of a surface of complexity
`c` with a finite discrete space of `m` points, that is `m` disjoint copies of the surface, has
complexity `m * c`. -/
theorem hasChiMinus_prod_of_finite {D S : Type*} [TopologicalSpace D] [DiscreteTopology D]
    [Finite D] [TopologicalSpace S] {c : ℕ} (h : HasChiMinus S c) :
    HasChiMinus (D × S) (Nat.card D * c) := by
  classical
  have := Fintype.ofFinite D
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  have key := hasChiMinus_of_fintype (S := D × S) (ι := D × Fin k)
    (fun i => ({i.1} : Set D) ×ˢ C i.2) (fun i => g i.2) (fun i => n i.2)
    (fun i => (isOpen_discrete _).prod (hopen i.2)) ?_ ?_ ?_
  · rw [Nat.card_eq_fintype_card]
    simpa [Fintype.sum_prod_type] using key
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 : i.1 = j.1 := (Set.mem_singleton_iff.1 hx.1).symm.trans (Set.mem_singleton_iff.1 hx'.1)
    have h2 : i.2 ≠ j.2 := fun h2 => hij (Prod.ext h1 h2)
    exact Set.disjoint_left.1 (hdisj h2) hx.2 hx'.2
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x.2)
    exact Set.mem_iUnion.2 ⟨(x.1, j), rfl, hj⟩
  · intro i
    refine (htype i.2).of_homeomorph
      { toFun := fun s => ⟨(i.1, (s : S)), rfl, s.2⟩
        invFun := fun x => ⟨(x : D × S).2, x.2.2⟩
        left_inv := fun s => rfl
        right_inv := fun x => Subtype.ext (Prod.ext (Set.mem_singleton_iff.1 x.2.1).symm rfl)
        continuous_toFun := Continuous.subtype_mk
          (continuous_const.prodMk continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (continuous_snd.comp continuous_subtype_val) _ }

/-- Property.  The complexity is additive over a partition into open and closed parts: if
`κ` is a continuous map from a surface of complexity `c` to a finite discrete space, the fibres
of `κ` are surfaces whose complexities add up to `c`. -/
theorem exists_hasChiMinus_preimage {S ι : Type*} [TopologicalSpace S] [TopologicalSpace ι]
    [DiscreteTopology ι] [Fintype ι] {c : ℕ} (h : HasChiMinus S c) (κ : S → ι)
    (hκ : Continuous κ) :
    ∃ cs : ι → ℕ, (∀ i, HasChiMinus ↥(κ ⁻¹' {i}) (cs i)) ∧ ∑ i, cs i = c := by
  classical
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  -- `κ` is constant on each piece
  have hne : ∀ j, ∃ x, x ∈ C j := fun j =>
    let ⟨x⟩ := (htype j).nonempty
    ⟨x.1, x.2⟩
  choose pt hpt using hne
  have hconst : ∀ j, ∀ x ∈ C j, κ x = κ (pt j) := by
    intro j x hx
    have hconn : ConnectedSpace ↥(C j) := (htype j).connectedSpace
    exact PreconnectedSpace.constant (α := ↥(C j)) inferInstance
      (f := fun y : ↥(C j) => κ y) (hκ.comp continuous_subtype_val) (x := ⟨x, hx⟩)
      (y := ⟨pt j, hpt j⟩)
  refine ⟨fun i => ∑ j : {j : Fin k // κ (pt j) = i},
    chiMinusOfType (g j) (n j), fun i => ?_, ?_⟩
  · refine hasChiMinus_of_fintype (S := ↥(κ ⁻¹' {i}))
      (ι := {j : Fin k // κ (pt j) = i})
      (fun j => Subtype.val ⁻¹' C j) (fun j => g j) (fun j => n j)
      (fun j => (hopen j).preimage continuous_subtype_val) ?_ ?_ ?_
    · intro a b hab
      have hab' : (a : Fin k) ≠ b := fun h => hab (Subtype.ext h)
      exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj hab') hx hx'
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ (x : S))
      have hx : κ (x : S) = i := x.2
      exact Set.mem_iUnion.2 ⟨⟨j, (hconst j _ hj).symm.trans hx⟩, hj⟩
    · intro j
      refine (htype j).of_homeomorph
        { toFun := fun s => ⟨⟨(s : S), (hconst j _ s.2).trans j.2⟩, s.2⟩
          invFun := fun x => ⟨((x : ↥(κ ⁻¹' {i})) : S), x.2⟩
          left_inv := fun s => rfl
          right_inv := fun x => rfl
          continuous_toFun := Continuous.subtype_mk
            (Continuous.subtype_mk continuous_subtype_val _) _
          continuous_invFun := Continuous.subtype_mk
            (continuous_subtype_val.comp continuous_subtype_val) _ }
  · have h1 : ∀ i : ι, ∑ j : {j : Fin k // κ (pt j) = i},
        chiMinusOfType (g j) (n j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => κ (pt j) = i),
          chiMinusOfType (g j) (n j) := fun i =>
      (Finset.sum_subtype _ (fun j => by simp) fun j => chiMinusOfType (g j) (n j)).symm
    simp only [h1]
    exact Finset.sum_fiberwise _ _ _

/-- Value.  Two spheres side by side have complexity `0`. -/
theorem hasChiMinus_two_spheres :
    HasChiMinus (↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} ⊕
      ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) 0 :=
  hasChiMinus_sum hasChiMinus_sphere hasChiMinus_sphere

/-- Value.  A sphere next to a closed surface of genus two has complexity `2`: the sphere
contributes `0`, not `-2`, so the complexity is not `max (-χ) 0` of the whole surface, which
would be `0` here. -/
theorem hasChiMinus_sphere_sum_standard_two :
    HasChiMinus (↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} ⊕ standard 2) 2 :=
  hasChiMinus_sum hasChiMinus_sphere hasChiMinus_standard_two

/-- Value.  Closed surfaces of genus two and three side by side have complexity `2 + 4`. -/
theorem hasChiMinus_standard_two_sum_standard_three :
    HasChiMinus (standard 2 ⊕ standard 3) 6 :=
  hasChiMinus_sum hasChiMinus_standard_two hasChiMinus_standard_three

/-- Property.  A space with a complexity is compact. -/
theorem compactSpace_of_hasChiMinus {S : Type*} [TopologicalSpace S] {c : ℕ}
    (h : HasChiMinus S c) : CompactSpace S := by
  obtain ⟨k, C, g, n, -, -, hcover, htype, -⟩ := h
  refine ⟨?_⟩
  rw [← hcover]
  refine isCompact_iUnion fun j => ?_
  have := BasicSanity.compactSpace_of_isOfType (htype j)
  exact isCompact_iff_compactSpace.2 this

/-- Non-example.  The plane has no complexity: it is not compact. -/
theorem not_hasChiMinus_plane (c : ℕ) : ¬ HasChiMinus (EuclideanSpace ℝ (Fin 2)) c := by
  intro h
  have := compactSpace_of_hasChiMinus h
  exact (NoncompactSpace.noncompact_univ (X := EuclideanSpace ℝ (Fin 2))) isCompact_univ

/-- Non-example.  The real line has no complexity. -/
theorem not_hasChiMinus_real (c : ℕ) : ¬ HasChiMinus ℝ c := by
  intro h
  have := compactSpace_of_hasChiMinus h
  exact (NoncompactSpace.noncompact_univ (X := ℝ)) isCompact_univ

/-! ### The complexity is determined by the surface -/

/-- Property.  A space has at most one complexity: the pieces of a decomposition are the
connected components of the space, and the type of a connected surface is determined by its
topology. -/
theorem hasChiMinus_unique {S : Type*} [TopologicalSpace S] {c c' : ℕ}
    (h : HasChiMinus S c) (h' : HasChiMinus S c') : c = c' := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, hc⟩ := h
  obtain ⟨k', C', g', n', hopen', hdisj', hcover', htype', hc'⟩ := h'
  have hconn : ∀ j, IsConnected (C j) := fun j =>
    isConnected_iff_connectedSpace.2 (BasicSanity.connectedSpace_of_isOfType (htype j))
  have hconn' : ∀ j, IsConnected (C' j) := fun j =>
    isConnected_iff_connectedSpace.2 (BasicSanity.connectedSpace_of_isOfType (htype' j))
  have hclosed := isClosed_of_disjoint_open_cover C hopen hdisj hcover
  have hclosed' := isClosed_of_disjoint_open_cover C' hopen' hdisj' hcover'
  have key : ∀ j, ∃ j', C j = C' j' := by
    intro j
    obtain ⟨x, hx⟩ := (hconn j).nonempty
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 (hcover'.symm ▸ Set.mem_univ x)
    exact ⟨j', Set.Subset.antisymm
      ((hconn j).isPreconnected.subset_isClopen ⟨hclosed' j', hopen' j'⟩ ⟨x, hx, hj'⟩)
      ((hconn' j').isPreconnected.subset_isClopen ⟨hclosed j, hopen j⟩ ⟨x, hj', hx⟩)⟩
  have key' : ∀ j', ∃ j, C j = C' j' := by
    intro j'
    obtain ⟨x, hx⟩ := (hconn' j').nonempty
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
    exact ⟨j, Set.Subset.antisymm
      ((hconn j).isPreconnected.subset_isClopen ⟨hclosed' j', hopen' j'⟩ ⟨x, hj, hx⟩)
      ((hconn' j').isPreconnected.subset_isClopen ⟨hclosed j, hopen j⟩ ⟨x, hx, hj⟩)⟩
  choose σ hσ using key
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have heq : C i = C j := by rw [hσ i, hσ j, hij]
    have hd : Disjoint (C i) (C j) := hdisj hne
    rw [heq, disjoint_self] at hd
    exact (hconn j).nonempty.ne_empty hd
  have hsurj : Function.Surjective σ := by
    intro j'
    obtain ⟨j, hj⟩ := key' j'
    refine ⟨j, ?_⟩
    by_contra hne
    have hd : Disjoint (C' (σ j)) (C' j') := hdisj' hne
    rw [← hσ j, hj, disjoint_self] at hd
    exact (hconn' j').nonempty.ne_empty hd
  have htypes : ∀ j, chiMinusOfType (g j) (n j) = chiMinusOfType (g' (σ j)) (n' (σ j)) := by
    intro j
    have h2 := htype' (σ j)
    rw [← hσ j] at h2
    obtain ⟨hg, hn, -⟩ := BasicSanity.type_unique (htype j) h2
    rw [hg, hn]
  rw [hc, hc']
  exact Fintype.sum_bijective σ ⟨hinj, hsurj⟩ _ _ htypes

/-- Property.  Once one complexity of a space is known, it is the only one. -/
theorem hasChiMinus_iff_eq {S : Type*} [TopologicalSpace S] {c : ℕ} (h : HasChiMinus S c)
    (c' : ℕ) : HasChiMinus S c' ↔ c' = c :=
  ⟨fun h' => hasChiMinus_unique h' h, fun h' => h' ▸ h⟩

/-- Value.  The complexity of the closed surface of genus `g` is `2 g - 2` and no other
number. -/
theorem hasChiMinus_standard_iff (g c : ℕ) : HasChiMinus (standard g) c ↔ c = 2 * g - 2 :=
  hasChiMinus_iff_eq (hasChiMinus_standard g) c

/-- Value.  The only complexity of the sphere is `0`. -/
theorem hasChiMinus_sphere_iff (c : ℕ) :
    HasChiMinus ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} c ↔ c = 0 :=
  hasChiMinus_iff_eq hasChiMinus_sphere c

/-- Non-example.  The closed surface of genus two does not have complexity `0`. -/
theorem not_hasChiMinus_standard_two_zero : ¬ HasChiMinus (standard 2) 0 := fun h =>
  absurd ((hasChiMinus_standard_iff 2 0).1 h) (by decide)

/-- Value.  A sphere next to a closed surface of genus two has complexity `2` and no other:
in particular not `0`, the value of `max (-χ) 0` for the whole surface. -/
theorem hasChiMinus_standard_zero_sum_standard_two_iff (c : ℕ) :
    HasChiMinus (standard 0 ⊕ standard 2) c ↔ c = 2 :=
  hasChiMinus_iff_eq (hasChiMinus_sum (hasChiMinus_standard 0) (hasChiMinus_standard 2)) c

/-! ### Surfaces with boundary -/

/-- Example.  The closed annulus `1/2 ≤ ‖x‖ ≤ 1` of the plane has complexity `0`. -/
theorem hasChiMinus_annulus :
    HasChiMinus ↥{x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} 0 :=
  hasChiMinus_of_isOfType BasicSanity.isOfType_annulus

/-- The pair of pants as a set of points of the plane: the closed unit disc minus the open
discs of radius `1/4` about `(-1/2, 0)` and `(1/2, 0)`. -/
theorem pants_eq :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      (ball !₂[-(1 / 2), 0] (1 / 4) ∪ ball !₂[1 / 2, 0] (1 / 4)) =
    {x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} := by
  ext x
  simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, Set.mem_union, mem_ball, not_or,
    not_lt, Set.mem_ofPred_eq]

/-- Value.  The pair of pants, the set of points of the closed unit disc of the plane at
distance at least `1/4` from `(-1/2, 0)` and from `(1/2, 0)`, has genus zero and three boundary
circles, so `-χ = 1`: its complexity is `1` and no other number.  The boundary circles count:
the genus alone would give `0`. -/
theorem hasChiMinus_pants_iff (c : ℕ) :
    HasChiMinus ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} c ↔ c = 1 :=
  hasChiMinus_iff_eq
    (hasChiMinus_of_isOfType ((((BasicSanity.isOfType_pants_iff 0 3 0).2
      ⟨rfl, rfl, rfl⟩)).of_homeomorph (Homeomorph.setCongr pants_eq))) c

/-- Value.  The one-holed torus, the torus `Circle × Circle` minus the open disc
`Re z + Re w + 3 Re z Re w > 1` around the point `(1, 1)`, has genus one and one boundary circle,
so `-χ = 1`: its complexity is `1` and no other number, whereas the torus has complexity `0`. -/
theorem hasChiMinus_oneHoledTorus_iff (c : ℕ) :
    HasChiMinus ↥{q : Circle × Circle |
      (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1} c ↔ c = 1 :=
  hasChiMinus_iff_eq
    (hasChiMinus_of_isOfType
      ((BasicSanity.isOfType_oneHoledTorus_iff 1 1 0).2 ⟨rfl, rfl, rfl⟩)) c

/-- Value.  Genus `g` and one boundary circle, the shape of a Seifert surface of a knot of
genus `g`: a closed surface of genus `g` minus an open disc has complexity `max (2 g - 1) 0`
and no other.  For `g = 0` this is a closed disc, of complexity `0`. -/
theorem hasChiMinus_compl_disc_iff {M : Type*} [TopologicalSpace M] {g : ℕ}
    (h : IsOfType M g 0 0) (D : EuclideanSpace ℝ (Fin 2) → M) (hD : Topology.IsOpenEmbedding D)
    (c : ℕ) : HasChiMinus ↥(D '' {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ < 1})ᶜ c ↔
      c = 2 * g - 1 := by
  have hball : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = {v | ‖v‖ < 1} := by
    ext v
    simp
  have h1 := BasicSanity.isOfType_compl_discs (n := 1) h (fun _ => D) (fun _ => hD)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) ∅ (fun _ => by simp)
  have hset : ((⋃ _ : Fin 1, D '' ball 0 1) ∪ ((∅ : Finset M) : Set M))ᶜ =
      (D '' {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ < 1})ᶜ := by
    rw [← hball]
    simp [Set.iUnion_const]
  exact hasChiMinus_iff_eq
    (hasChiMinus_of_isOfType_one (h1.of_homeomorph (Homeomorph.setCongr hset))) c

/-- Value.  The closed unit disc of the plane minus `k` open round discs, whose closures are
pairwise disjoint and lie in the open unit disc, has `k + 1` boundary circles and genus zero:
its complexity is `max (k - 1) 0` and no other number. -/
theorem hasChiMinus_disc_with_holes_iff {k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin 2))
    (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))
    (m : ℕ) :
    HasChiMinus ↥{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1 ∧ ∀ i, r i ≤ dist x (c i)} m ↔
      m = k - 1 := by
  have hset : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, ball (c i) (r i) =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1 ∧ ∀ i, r i ≤ dist x (c i)} := by
    ext x
    simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, Set.mem_iUnion, mem_ball,
      not_exists, not_lt, Set.mem_ofPred_eq]
  have h1 := hasChiMinus_of_isOfType ((BasicSanity.isOfType_disc_with_holes c r hr hsub
    hdisj).of_homeomorph (Homeomorph.setCongr hset))
  have h2 : chiMinusOfType 0 (k + 1) = k - 1 := by
    unfold chiMinusOfType
    omega
  rw [h2] at h1
  exact hasChiMinus_iff_eq h1 m

/-- Example.  Every genus and every number of boundary circles occur: the closed surface of
genus `g` contains a compact subsurface of genus `g` with `n` boundary circles, and its
complexity is `max (2 g + n - 2) 0` and no other number. -/
theorem exists_hasChiMinus_iff (g n : ℕ) :
    ∃ A : Set (standard g), IsOfType A g n 0 ∧ ∀ c, HasChiMinus A c ↔ c = 2 * g + n - 2 := by
  obtain ⟨A, hA⟩ := BasicSanity.exists_isOfType_iff g n 0
  have h := (hA g n 0).2 ⟨rfl, rfl, rfl⟩
  exact ⟨A, h, fun c => hasChiMinus_iff_eq (hasChiMinus_of_isOfType h) c⟩

/-- Value.  A pair of pants next to a one-holed torus has complexity `1 + 1 = 2` and no
other. -/
theorem hasChiMinus_pants_sum_oneHoledTorus_iff (c : ℕ) :
    HasChiMinus (↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} ⊕
      ↥{q : Circle × Circle |
        (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1}) c ↔ c = 2 :=
  hasChiMinus_iff_eq
    (hasChiMinus_sum ((hasChiMinus_pants_iff 1).2 rfl) ((hasChiMinus_oneHoledTorus_iff 1).2 rfl)) c

/-! ### The Euler characteristic -/

open scoped Manifold ContDiff in
/-- Agreement with the sources.  The complexity of a compact oriented surface `S`, with or without
boundary, is the sum of `max (-χ(Sᵢ)) 0` over its connected components `Sᵢ`, and no other number,
with `χ` the Euler characteristic of singular homology. -/
theorem hasChiMinus_iff_sum_components {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (c : ℕ) :
    HasChiMinus S c ↔ (c : ℤ) = ∑ᶠ K : ConnectedComponents S,
      max (-AlgebraicTopology.eulerCharacteristic (ConnectedComponents.mk ⁻¹' {K} : Set S)) 0 :=
  Checks.hasChiMinus_iff_sum_components o c

/-- The unit sphere of `ℝ³` is the set of unit vectors. -/
theorem sphere_eq :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = {q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} := by
  ext q
  simp

/-- The Euler characteristic of singular homology of the unit sphere of `ℝ³` is `2`. -/
theorem eulerCharacteristic_sphere :
    AlgebraicTopology.eulerCharacteristic ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} = 2 := by
  rw [← sphere_eq]
  have h1 := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_three_terms
      (fun n hn => by
        rw [AlgebraicTopology.BettiNumberSanity.sphere_of_ne (by omega) (by omega) 0, map_zero]),
    AlgebraicTopology.BettiNumberSanity.zero_of_pathConnected,
    AlgebraicTopology.BettiNumberSanity.one_sphere_two,
    AlgebraicTopology.BettiNumberSanity.two_sphere_two, map_one, map_zero]
  norm_num

/-- Link with `AlgebraicTopology.eulerCharacteristic`.  If the Euler characteristic of a
connected surface of type `(g, n)` is `2 - 2 g - n`, as it is for every compact surface, then
its complexity is `max (-χ) 0`, with `χ` the Euler characteristic of singular homology. -/
theorem hasChiMinus_max_neg_eulerCharacteristic {S : Type} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0)
    (hχ : AlgebraicTopology.eulerCharacteristic S = 2 - 2 * (g : ℤ) - (n : ℤ)) :
    HasChiMinus S (max (-AlgebraicTopology.eulerCharacteristic S) 0).toNat := by
  have h1 : (max (-AlgebraicTopology.eulerCharacteristic S) 0).toNat = chiMinusOfType g n := by
    rw [hχ]
    unfold chiMinusOfType
    omega
  rw [h1]
  exact hasChiMinus_of_isOfType h

/-- Link with `AlgebraicTopology.eulerCharacteristic`.  For the sphere, of type `(0, 0)`, the
number `2 - 2 g - n` is the Euler characteristic, and the complexity is `max (-χ) 0`. -/
theorem hasChiMinus_sphere_max_neg_eulerCharacteristic :
    HasChiMinus ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}
      (max (-AlgebraicTopology.eulerCharacteristic
        ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) 0).toNat :=
  hasChiMinus_max_neg_eulerCharacteristic BasicSanity.isOfType_unit_vectors.1
    (by rw [eulerCharacteristic_sphere]; norm_num)

/-- Link with `AlgebraicTopology.eulerCharacteristic`.  For the closed disc, of type `(0, 1)`,
the number `2 - 2 g - n` is the Euler characteristic, and the complexity is `max (-χ) 0`. -/
theorem hasChiMinus_closedDisc_max_neg_eulerCharacteristic :
    HasChiMinus ↥{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1}
      (max (-AlgebraicTopology.eulerCharacteristic
        ↥{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1}) 0).toNat := by
  have hset : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} := by
    ext x
    simp
  rw [← hset]
  exact hasChiMinus_max_neg_eulerCharacteristic BasicSanity.isOfType_closedDisc
    (by rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_closedBall]; norm_num)

/-- Link with `AlgebraicTopology.eulerCharacteristic`.  For the annulus `S¹ × [0, 1]`, of type
`(0, 2)`, the number `2 - 2 g - n` is the Euler characteristic `0`: the cut-off `max (-χ) 0` is
reached with equality and the complexity is `0`, not the number `2` of boundary circles. -/
theorem hasChiMinus_cylinder_max_neg_eulerCharacteristic :
    HasChiMinus (Circle × unitInterval)
      (max (-AlgebraicTopology.eulerCharacteristic (Circle × unitInterval)) 0).toNat :=
  hasChiMinus_max_neg_eulerCharacteristic isOfType_cylinder
    (by rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_annulus]; norm_num)

/-- Value.  The annulus `S¹ × [0, 1]` has Euler characteristic `0` and complexity `0`, and no
other complexity. -/
theorem hasChiMinus_cylinder_iff (c : ℕ) :
    HasChiMinus (Circle × unitInterval) c ↔
      (c : ℤ) = max (-AlgebraicTopology.eulerCharacteristic (Circle × unitInterval)) 0 := by
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_annulus,
    hasChiMinus_iff_eq (hasChiMinus_of_isOfType isOfType_cylinder) c]
  norm_num [chiMinusOfType]

end Surface.ChiMinusSanity
