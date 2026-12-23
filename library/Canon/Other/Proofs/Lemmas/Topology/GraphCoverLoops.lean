import Canon.Other.Proofs.Lemmas.Topology.GateWords
import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Loops in a space covered along a graph

Let a space be covered by open simply connected pieces, one for each vertex of a graph, two of
which meet only in the path connected gates of the edges between them. If a multiplicative value
of paths takes on each edge a value that, up to frames at the vertices, is a free generator of a
subgroup, then a loop is trivial exactly when its value is, and the values of loops at a vertex
lie in the conjugate of this subgroup by its frame.

## Main results

* `Canon.GraphCover.exists_word`, `Canon.GraphCover.eq_refl_of_value_eq_one`
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

/-- A multiplicative value of paths is `1` on constant paths. -/
theorem value_refl_eq_one {X G : Type*} [TopologicalSpace X] [Group G]
    {Φ : ∀ {a b : X}, Quotient a b → G}
    (hΦ : ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c), Φ (p.trans q) = Φ q * Φ p) (a : X) :
    Φ (Quotient.refl a) = 1 := by
  have := hΦ (Quotient.refl a) (Quotient.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at this
  exact left_eq_mul.1 this

/-- A cover of a space along a graph: an open simply connected piece with a point for each vertex
and a path connected gate with a point for each edge, in the pieces of the two ends, such that
pieces meet only in gates. -/
structure GraphCover (X V E : Type*) [TopologicalSpace X] where
  /-- The piece of a vertex. -/
  piece : V → Set X
  isOpen_piece : ∀ v, IsOpen (piece v)
  isSimplyConnected_piece : ∀ v, IsSimplyConnected (piece v)
  exists_mem_piece : ∀ x, ∃ v, x ∈ piece v
  /-- The point of a vertex. -/
  centre : V → X
  centre_mem : ∀ v, centre v ∈ piece v
  /-- The gate of an edge. -/
  gate : E → Set X
  isPathConnected_gate : ∀ e, IsPathConnected (gate e)
  /-- The point of an edge. -/
  middle : E → X
  middle_mem : ∀ e, middle e ∈ gate e
  /-- The first end of an edge. -/
  src : E → V
  /-- The second end of an edge. -/
  tgt : E → V
  gate_subset : ∀ e, gate e ⊆ piece (src e) ∩ piece (tgt e)
  exists_gate : ∀ i j x, i ≠ j → x ∈ piece i → x ∈ piece j →
    ∃ e, x ∈ gate e ∧ (src e = i ∧ tgt e = j ∨ src e = j ∧ tgt e = i)

variable {X V E G : Type*} [TopologicalSpace X] [Group G] (C : GraphCover X V E)

/-- A path from the point of a vertex inside its piece. -/
def GraphCover.spoke (v : V) {x : X} (hx : x ∈ C.piece v) : Path (C.centre v) x :=
  ((C.isSimplyConnected_piece v).isPathConnected.joinedIn _ (C.centre_mem v) _ hx).somePath

theorem GraphCover.range_spoke (v : V) {x : X} (hx : x ∈ C.piece v) :
    range (C.spoke v hx) ⊆ C.piece v :=
  range_subset_iff.2 (JoinedIn.somePath_mem _)

variable {Φ : ∀ {a b : X}, Quotient a b → G}
  (hΦ : ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c), Φ (p.trans q) = Φ q * Φ p)
  {κ : V → G} {ℓ : E → G}
  (hedge : ∀ e, ∃ (p : Path (C.centre (C.src e)) (C.middle e))
    (q : Path (C.middle e) (C.centre (C.tgt e))), range p ⊆ C.piece (C.src e) ∧
      range q ⊆ C.piece (C.tgt e) ∧
      Φ (cls (p.trans q)) = κ (C.tgt e) * ℓ e * (κ (C.src e))⁻¹)
  [PathConnectedSpace X]

include hΦ hedge in
/-- The value of a loop at the point of a vertex is a word in the values of the edges, and the
loop is trivial if the word is. -/
theorem GraphCover.exists_word (v : V) (p : Quotient (C.centre v) (C.centre v)) :
    ∃ w : FreeGroup E,
      Φ p = κ v * FreeGroup.lift ℓ w * (κ v)⁻¹ ∧ (w = 1 → p = Quotient.refl _) := by
  classical
  have hone := value_refl_eq_one hΦ
  let η : ∀ i, Quotient (C.centre v) (C.centre i) := fun i =>
    cls (PathConnectedSpace.somePath _ _)
  choose src tgt hsrc htgt hval using hedge
  let θ : FreeGroup E →* FundamentalGroup X (C.centre v) := FreeGroup.lift fun e =>
    FundamentalGroup.fromPath
      (((η (C.src e)).trans (cls ((src e).trans (tgt e)))).trans (η (C.tgt e)).symm)
  let Good : ∀ i j, Quotient (C.centre i) (C.centre j) → Prop := fun i j q =>
    ∃ w, Φ q = κ j * FreeGroup.lift ℓ w * (κ i)⁻¹ ∧
      ((η i).trans q).trans (η j).symm = (θ w).toPath
  have hrefl : ∀ i, Good i i (Quotient.refl _) := fun i =>
    ⟨1, by simp [hone], by simp [Path.Homotopic.Quotient.trans_symm]; rfl⟩
  have htrans : ∀ i j k q r, Good i j q → Good j k r → Good i k (q.trans r) := by
    rintro i j k q r ⟨u, hu, hu'⟩ ⟨w, hw, hw'⟩
    refine ⟨w * u, by rw [hΦ, hu, hw, map_mul]; group, ?_⟩
    rw [map_mul, show (θ w * θ u).toPath = (θ u).toPath.trans (θ w).toPath from rfl, ← hu', ← hw']
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (η j).symm]
    simp [Path.Homotopic.Quotient.symm_trans]
  have hinv : ∀ a b (q : Quotient a b), Φ q.symm = (Φ q)⁻¹ := fun a b q => by
    rw [eq_inv_iff_mul_eq_one, ← hΦ, Path.Homotopic.Quotient.trans_symm, hone]
  have hsymm : ∀ i j q, Good i j q → Good j i q.symm := by
    rintro i j q ⟨w, hw, hw'⟩
    refine ⟨w⁻¹, by rw [hinv, hw, map_inv]; group, ?_⟩
    rw [map_inv]
    refine eq_inv_of_mul_eq_one_right (a := θ w)
      (b := FundamentalGroup.fromPath (((η j).trans q.symm).trans (η i).symm)) ?_
    show (((η j).trans q.symm).trans (η i).symm).trans (θ w).toPath = Quotient.refl _
    rw [← hw']
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (η i).symm]
    simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rw [← Path.Homotopic.Quotient.trans_assoc q.symm]
    simp
  have hstep : ∀ e, Good (C.src e) (C.tgt e) (cls ((src e).trans (tgt e))) := fun e =>
    ⟨FreeGroup.of e, by rw [hval, FreeGroup.lift_apply_of], by simp [θ]⟩
  -- changing the piece at a point of a gate
  have hswitch : ∀ i j x (hi : x ∈ C.piece i) (hj : x ∈ C.piece j),
      Good i j ((cls (C.spoke i hi)).trans (cls (C.spoke j hj)).symm) := by
    intro i j x hi hj
    rcases eq_or_ne i j with rfl | hij
    · simpa using hrefl i
    obtain ⟨e, he, hends⟩ := C.exists_gate i j x hij hi hj
    let r := ((C.isPathConnected_gate e).joinedIn _ (C.middle_mem e) _ he).somePath
    have hr : range r ⊆ C.gate e := range_subset_iff.2 (JoinedIn.somePath_mem _)
    have key : ∀ (hs : x ∈ C.piece (C.src e)) (ht : x ∈ C.piece (C.tgt e)),
        Good (C.src e) (C.tgt e) ((cls (C.spoke _ hs)).trans (cls (C.spoke _ ht)).symm) := by
      intro hs ht
      rw [IsSimplyConnected.mk_eq_mk (C.isSimplyConnected_piece _) (C.spoke _ hs) ((src e).trans r)
          (C.range_spoke _ _) (by
            rw [Path.trans_range]
            exact union_subset (hsrc e) (hr.trans ((C.gate_subset e).trans inter_subset_left))),
        IsSimplyConnected.mk_eq_mk (C.isSimplyConnected_piece _) (C.spoke _ ht)
          ((tgt e).symm.trans r)
          (C.range_spoke _ _) (by
            rw [Path.trans_range, Path.symm_range]
            exact union_subset (htgt e) (hr.trans ((C.gate_subset e).trans inter_subset_right)))]
      convert hstep e using 1
      rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm]
      simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (cls r)]
      simp
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key hi hj
    · have := hsymm _ _ _ (key hj hi)
      rwa [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at this
  let U : X → Set X := fun x => C.piece (C.exists_mem_piece x).choose
  have hall : ∀ {a c : X} (q : Quotient a c) i j (ha : a ∈ C.piece i) (hc : c ∈ C.piece j),
      Good i j (((cls (C.spoke i ha)).trans q).trans (cls (C.spoke j hc)).symm) := by
    intro a c q
    refine pathClass_induction_of_small (U := U) (fun x => C.isOpen_piece _)
      (fun x => (C.exists_mem_piece x).choose_spec)
      (P := fun {a c} q => ∀ i j (ha : a ∈ C.piece i) (hc : c ∈ C.piece j),
        Good i j (((cls (C.spoke i ha)).trans q).trans (cls (C.spoke j hc)).symm)) ?_ ?_ q
    · intro z a c q hq i j ha hc
      obtain ⟨k, hk⟩ : ∃ k, U z = C.piece k := ⟨_, rfl⟩
      rw [hk] at hq
      have hak : a ∈ C.piece k := hq ⟨0, q.source⟩
      have hck : c ∈ C.piece k := hq ⟨1, q.target⟩
      rw [IsSimplyConnected.mk_eq_mk (C.isSimplyConnected_piece k) q
        ((C.spoke k hak).symm.trans (C.spoke k hck)) hq
        (by
          rw [Path.trans_range, Path.symm_range]
          exact union_subset (C.range_spoke _ _) (C.range_spoke _ _))]
      convert htrans i k j _ _ (hswitch i k a ha hak) (hswitch k j c hck hc) using 1
      simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
    · intro a c d q r hq hr i j ha hd
      obtain ⟨k, hk⟩ := C.exists_mem_piece c
      convert htrans i k j _ _ (hq i k ha hk) (hr k j hk hd) using 1
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (cls (C.spoke k hk)).symm]
      simp
  obtain ⟨w, hw, hw'⟩ := hall p v v (C.centre_mem v) (C.centre_mem v)
  rw [IsSimplyConnected.mk_eq_mk (C.isSimplyConnected_piece v) (C.spoke v (C.centre_mem v))
    (Path.refl _)
    (C.range_spoke _ _) (by rw [Path.refl_range]; simpa using C.centre_mem v),
    ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm] at hw hw'
  simp at hw hw'
  refine ⟨w, hw, ?_⟩
  rintro rfl
  rw [map_one] at hw'
  calc p = (η v).symm.trans (((η v).trans (p.trans (η v).symm)).trans (η v)) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (η v).symm]
        simp
    _ = Quotient.refl _ := by
        rw [hw', show FundamentalGroup.toPath (1 : FundamentalGroup X (C.centre v)) =
          Quotient.refl _ from rfl]
        simp

include hΦ hedge in
/-- If the values of the edges generate freely, only the trivial loops have the value `1`. -/
theorem GraphCover.eq_refl_of_value_eq_one (hℓ : Function.Injective (FreeGroup.lift ℓ)) {x : X}
    (p : Quotient x x) (hp : Φ p = 1) : p = Quotient.refl x := by
  obtain ⟨v, hv⟩ := C.exists_mem_piece x
  let γ : Quotient (C.centre v) x := cls (C.spoke v hv)
  obtain ⟨w, hw, hw'⟩ := C.exists_word hΦ hedge v ((γ.trans p).trans γ.symm)
  rw [hΦ, hΦ, hp, one_mul, ← hΦ, Path.Homotopic.Quotient.trans_symm] at hw
  rw [value_refl_eq_one hΦ, eq_comm, conj_eq_one_iff] at hw
  have := hw' (hℓ (by rw [hw, map_one]))
  calc p = γ.symm.trans (((γ.trans p).trans γ.symm).trans γ) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc γ.symm]
        simp
    _ = Quotient.refl x := by rw [this]; simp

end Canon
