import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.ArcExchange
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Counit
import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Bigon
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArcShape
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeDegree
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.MullerBasis
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.BigonModel

/-!
# Independence of Müller's basis of the bigon

On a disc with two marked points on the boundary the diagrams of Müller's basis are parallel
crossing arcs with one sign on all ends, one class for each number and sign. An algebra map to the
ring that takes the four arcs to the Kronecker delta kills the two bad arcs; graded by the sum of
the signs on one edge it separates these diagrams.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.linearIndepOn_signedMullerBasis_bigon`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.Skein

/-- An isotopy of tangles carries every state to a state. -/
lemma Tangle.IsIsotopic.exists_endEquiv_state {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {T T' : Tangle F}
    (h : T.IsIsotopic T') :
    ∃ f : T'.End ≃ T.End, ∀ σ : T.End → ℤˣ,
      StatedTangle.IsIsotopic ⟨T, σ⟩ ⟨T', σ ∘ f⟩ := by
  induction h with
  | rel T T' h =>
    obtain ⟨e, r, h⟩ := h
    let g : T.End ≃ T'.End := Equiv.prodShear e fun i =>
      ⟨fun b => xor (r i) b, fun b => xor (r i) b, fun b => by cases r i <;> simp,
        fun b => by cases r i <;> simp⟩
    exact ⟨g.symm, fun σ => .rel _ _ ⟨e, r, h, fun i b => congrArg σ (g.symm_apply_apply (i, b))⟩⟩
  | refl T => exact ⟨Equiv.refl _, fun σ => .refl _⟩
  | symm T T' _ ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f.symm, fun σ => ?_⟩
    have := hf (σ ∘ f.symm)
    rw [comp_assoc, f.symm_comp_self, comp_id] at this
    exact .symm _ _ this
  | trans T T' T'' _ _ ih ih' =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := ih'
    exact ⟨g.trans f, fun σ => .trans _ _ _ (hf σ) (hg (σ ∘ f))⟩

namespace Bigon

/-- Horizontal arcs lead from one edge to the other. -/
lemma not_sameBoundaryEdge_horizontalArcs {n : ℕ} (σ : Equiv.Perm (Fin n)) (η μ : Fin n → ℤˣ)
    (i : Fin n) :
    ¬SameBoundaryEdge ((horizontalArcs σ η μ).endPoint (i, false)).proj.1
      ((horizontalArcs σ η μ).endPoint (i, true)).proj.1 := fun h => by
  have h' := (sameBoundaryEdge_iff_val ((horizontalArcs σ η μ).isTangleBand.end_boundary i false)
    ((horizontalArcs σ η μ).isTangleBand.end_boundary i true)).1 h
  have hv : ∀ c : Bool, SmoothDisc.val ((horizontalArcs σ η μ).endPoint (i, c)).proj.1.1 0 =
      (2 * endTime c - 1) * halfWidth (arcPos n i) := fun c => by
    refine (congrArg (fun v => v 0) (DiscTangle.val_horizontal σ η μ i (endTime_mem c))).trans ?_
    simp [chordCoord]
  erw [hv false, hv true] at h'
  have := halfWidth_pos (sq_arcPos_lt n i)
  norm_num [endTime] at h'
  nlinarith

end Bigon

namespace BigonSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- An algebra map that is `1` on the arcs with equal signs is a unit on parallel arcs with one
sign in positive order. -/
lemma isUnit_apply_orientedTangle (χ : BigonSkeinAlgebra u →ₐ[R] R)
    (hχ : ∀ ε, χ (arc u ε ε) = 1) (n : ℕ) (ε : ℤˣ) :
    IsUnit (χ (StatedSkeinAlgebra.mk bigon.puncturedOrientation u
      (Bigon.orientedTangle (fun _ : Fin n => ε) fun _ => ε))) := by
  have h1 : ∀ n, χ (parallelArcs u (fun _ : Fin n => ε) fun _ => ε) = 1 := fun n => by
    induction n with
    | zero => rw [parallelArcs_zero, map_one]
    | succ n ih =>
      have e : (fun _ : Fin (n + 1) => ε) = Fin.snoc (fun _ : Fin n => ε) ε := by
        ext i
        induction i using Fin.lastCases <;> simp
      rw [e, parallelArcs_snoc, map_mul, hχ, ih, one_mul]
  obtain ⟨k, hk⟩ := Bigon.exists_smul_mk_horizontalArcs (u := u) (η := fun _ : Fin n => ε)
    (μ := fun _ => ε) (fun _ _ _ => le_rfl) (Equiv.refl _)
  have := h1 n
  rw [parallelArcs, tangleClass, Bigon.parallelTangle, hk, map_smul, smul_eq_mul] at this
  exact IsUnit.of_mul_eq_one_right _ this

/-- An algebra map that is `0` on the arcs with different signs vanishes on every diagram of one
crossing arc with different signs. -/
lemma apply_mk_eq_zero_of_crossing (χ : BigonSkeinAlgebra u →ₐ[R] R)
    (hχ : ∀ ν μ, ν ≠ μ → χ (arc u ν μ) = 0) {α : StatedTangle bigon.punctured}
    (hα : α.toTangle.IsEmbeddedDiagram) (h0 : α.numLoops = 0) (h1 : α.numArcs = 1)
    (hc : ∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1)
    (hs : Injective α.state) : χ (StatedSkeinAlgebra.mk bigon.puncturedOrientation u α) = 0 := by
  have hord : α.toTangle.IsPositivelyOrdered := fun p q h => by
    exfalso
    have key := DiscTangle.precedes_sides (P := bigon.marked) DiscTangle.bigon_poles.1
      DiscTangle.bigon_poles.2 h
    have hedge := sameBoundaryEdge_of_boundaryPrecedes h
    obtain ⟨i, b⟩ := p
    obtain ⟨j, c⟩ := q
    obtain rfl : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · rcases key with ⟨-, -, k⟩ | ⟨-, -, k⟩ <;> exact lt_irrefl _ k
    · cases b
      exacts [hc i hedge, hc i hedge.symm]
  set A : StatedTangle bigon.punctured := ⟨α.toTangle, fun _ => 1⟩
  set B : StatedTangle bigon.punctured :=
    Bigon.orientedTangle (fun _ : Fin 1 => (1 : ℤˣ)) fun _ => 1
  have hiso : A.IsIsotopic B := Bigon.isIsotopic_of_crossing (α := A) (β := B) hα
    (DiscTangle.isSimple_horizontalArcs _ _ _).1 h0 rfl h1 hord
    (DiscTangle.isPositivelyOrdered_orientedTangle _ _) hc
    (Bigon.not_sameBoundaryEdge_horizontalArcs _ _ _) (ε := 1) (fun _ => rfl)
    fun p => by obtain ⟨i, b⟩ := p; cases b <;> rfl
  obtain ⟨f, hf⟩ := (StatedTangle.IsIsotopic.toTangle hiso).exists_endEquiv_state
  rw [show StatedSkeinAlgebra.mk bigon.puncturedOrientation u α = _ from
    StatedSkeinAlgebra.mk_eq_of_isIsotopic (hf α.state)]
  set ν := α.state (f ((0 : Fin 1), false))
  set μ := α.state (f ((0 : Fin 1), true))
  have e : (⟨B.toTangle, α.state ∘ f⟩ : StatedTangle bigon.punctured) =
      Bigon.horizontalArcs (Equiv.refl _) (fun _ : Fin 1 => ν) fun _ => μ := by
    have hrev : (Fin.revPerm : Equiv.Perm (Fin 1)) = Equiv.refl _ := Subsingleton.elim _ _
    rw [← hrev]
    refine congrArg (StatedTangle.mk B.toTangle) (funext fun p => ?_)
    obtain ⟨i, b⟩ := p
    obtain rfl : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    cases b <;> rfl
  rw [e]
  exact hχ ν μ fun he => Bool.false_ne_true (congrArg Prod.snd (f.injective (hs he)))

end BigonSkeinAlgebra

namespace ReducedStatedSkeinAlgebra

variable {S : MarkedSurface} (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) {R : Type*} [CommRing R]
  (u : Rˣ)

open scoped Classical in
/-- Müller's basis of a bigon is linearly independent if an algebra map of the bigon algebra to
the ring takes the arcs to the Kronecker delta. -/
theorem linearIndepOn_signedMullerBasis_of_bigonModel (M : BigonModel S) (hM : S.BoundaryMarked)
    (χ : BigonSkeinAlgebra u →ₐ[R] R)
    (hχ : ∀ ν μ, χ (BigonSkeinAlgebra.arc u ν μ) = if ν = μ then (1 : R) else 0) :
    LinearIndepOn R id (signedMullerBasis S u) := by
  -- the degree on the right edge
  set w : bigon.punctured → ℤ := fun x => if (Bigon.stripInv x).1 = 1 then 1 else 0
  obtain ⟨D, hD⟩ := StatedSkeinAlgebra.exists_algHom_edgeDegree (w := w)
    (fun x y h => by simp only [w, Bigon.stripInv_eq_of_sameBoundaryEdge h]) χ
  have hor : IsOrientationPreserving S.puncturedOrientation bigon.puncturedOrientation
      M.diffeo.symm := M.orientation.symm_diffeomorph
  set G := D.comp (StatedSkeinAlgebra.mapHom hor u)
  have hG : ∀ α : StatedTangle S.punctured, G (StatedSkeinAlgebra.mk _ u α) =
      AddMonoidAlgebra.single ((α.map M.diffeo.symm).edgeDegree w)
        (χ (StatedSkeinAlgebra.mk _ u (α.map M.diffeo.symm))) := fun α => by
    rw [AlgHom.comp_apply, StatedSkeinAlgebra.mapHom_mk, hD]
  let e : S.carrier ≃ₜ closedBall (0 : ℂ) 1 := M.homeo.symm.trans SmoothDisc.toClosedBall
  -- it vanishes on the bad arcs
  obtain ⟨g, hg⟩ := exists_comp_quotientMap_eq (S := S) (f := G) fun α hα => by
    obtain ⟨⟨p, hp⟩, hn⟩ := hα
    obtain ⟨hl, ha⟩ := hp.numLoops_eq_zero_and_numArcs_eq_one
    have hsimple : α.toTangle.IsSimple :=
      ⟨hp.isEmbeddedDiagram, fun i => absurd i.isLt (by omega), hn⟩
    rw [hG]
    suffices h : χ (StatedSkeinAlgebra.mk bigon.puncturedOrientation u
        (α.map M.diffeo.symm)) = 0 by rw [h, AddMonoidAlgebra.single_zero]
    refine BigonSkeinAlgebra.apply_mk_eq_zero_of_crossing χ
      (fun ν μ h => by rw [hχ, if_neg h]) (hp.isEmbeddedDiagram.map _) hl ha
      (fun i => M.not_sameBoundaryEdge hM hsimple i) ?_
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    obtain rfl : i = j := Fin.ext <| by
      have : (i : ℕ) < α.numArcs := i.isLt
      have : (j : ℕ) < α.numArcs := j.isLt
      omega
    obtain ⟨b₀, h₁, h₂⟩ := hp.exists_state_eq i
    change α.state (i, b) = α.state (i, c) at he
    refine Prod.ext rfl ?_
    by_contra hbc
    cases b <;> cases c <;> cases b₀ <;> simp_all [Bool.not_false, Bool.not_true]
  -- the diagrams of the basis
  obtain ⟨p, hp⟩ : S.marked.Nonempty :=
    ⟨_, (M.marked_iff _).2 DiscTangle.bigon_poles.1⟩
  have hmuller : ∀ α : StatedTangle S.punctured, α.IsMullerDiagram →
      (α.map M.diffeo.symm).toTangle.IsEmbeddedDiagram ∧ α.numLoops = 0 ∧
      (α.map M.diffeo.symm).toTangle.IsPositivelyOrdered ∧
      (∀ i, ¬SameBoundaryEdge (M.diffeo.symm (α.endPoint (i, false)).proj.1)
        (M.diffeo.symm (α.endPoint (i, true)).proj.1)) ∧ ∃ ε, ∀ q, α.state q = ε := by
    rintro α ⟨hs, ho, -, hcorner⟩
    have hc := M.not_sameBoundaryEdge hM hs
    obtain ⟨ε, hε⟩ := hcorner p
    exact ⟨hs.1.map _, Tangle.IsSimple.numLoops_eq_zero_of_disc e hM hs, M.isPositivelyOrdered ho,
      hc, ε, fun q => hε q.1 (M.isParallelToCorner hM (hc q.1) hp) q.2⟩
  have hdeg : ∀ (α : StatedTangle bigon.punctured) (ε : ℤˣ), (∀ q, α.state q = ε) →
      (∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1) →
      α.edgeDegree w = α.numArcs * (ε : ℤ) := fun α ε hε hc => by
    have hone : ∀ i, w (α.endPoint (i, false)).proj.1 + w (α.endPoint (i, true)).proj.1 = 1 :=
      fun i => by
        have hx := (Bigon.isBoundaryPoint_iff (q := (α.endPoint (i, false)).proj)).1
          (α.isTangleBand.end_boundary i false)
        have hy := (Bigon.isBoundaryPoint_iff (q := (α.endPoint (i, true)).proj)).1
          (α.isTangleBand.end_boundary i true)
        have hne : (Bigon.stripInv (α.endPoint (i, false)).proj.1).1 ≠
            (Bigon.stripInv (α.endPoint (i, true)).proj.1).1 := fun e =>
          hc i (Bigon.sameBoundaryEdge_of_eq hx e)
        change (Bigon.stripInv (α.endPoint (i, false)).proj.1).1 = 0 ∨ _ at hx
        change (Bigon.stripInv (α.endPoint (i, true)).proj.1).1 = 0 ∨ _ at hy
        change _ ∨ (Bigon.stripInv (α.endPoint (i, false)).proj.1).1 = 1 at hx
        change _ ∨ (Bigon.stripInv (α.endPoint (i, true)).proj.1).1 = 1 at hy
        simp only [w]
        rcases hx with e | e <;> rcases hy with e' | e' <;> rw [e, e'] at hne ⊢ <;> simp_all
    simp only [StatedTangle.edgeDegree, Fintype.sum_prod_type, Fintype.sum_bool, hε, smul_eq_mul,
      ← mul_add]
    rw [Finset.sum_congr rfl fun i _ => show (ε : ℤ) *
      (w (α.endPoint (i, true)).proj.1 + w (α.endPoint (i, false)).proj.1) = (ε : ℤ) by
        rw [add_comm, hone, mul_one]]
    simp
  choose a ha hx using fun x : signedMullerBasis S u => x.2
  choose hemb hloop hord hcross ε hε using fun x : signedMullerBasis S u => hmuller _ (ha x)
  set deg : signedMullerBasis S u → ℤ := fun x => ((a x).numArcs : ℤ) * (ε x : ℤ)
  set c : signedMullerBasis S u → R := fun x =>
    χ (StatedSkeinAlgebra.mk bigon.puncturedOrientation u ((a x).map M.diffeo.symm))
  have hgx : ∀ x : signedMullerBasis S u,
      g (x : ReducedStatedSkeinAlgebra S u) = AddMonoidAlgebra.single (deg x) (c x) := fun x => by
    rw [hx x, mk, ← AlgHom.comp_apply, hg, hG,
      hdeg ((a x).map M.diffeo.symm) (ε x) (hε x) (hcross x)]
    rfl
  have hinj : Injective deg := fun x y hxy => by
    have hn : (a x).numArcs = (a y).numArcs := by
      have := congrArg Int.natAbs hxy
      simpa [deg, Int.natAbs_mul] using this
    have hεy : ∀ q, (a y).state q = ε x := fun q => by
      have hpos : ((a y).numArcs : ℤ) ≠ 0 := by have := q.1.isLt; omega
      rw [hε y q]
      refine Units.ext (mul_left_cancel₀ hpos ?_)
      simp only [deg, hn] at hxy
      exact hxy.symm
    refine Subtype.ext ((hx x).trans ((congrArg (quotientMap S u) ?_).trans (hx y).symm))
    have hiso := (Bigon.isIsotopic_of_crossing (α := (a x).map M.diffeo.symm)
      (β := (a y).map M.diffeo.symm) (hemb x) (hemb y) (hloop x) (hloop y) hn (hord x) (hord y)
      (hcross x) (hcross y) (ε := ε x) (hε x) hεy).map M.diffeo
    refine StatedSkeinAlgebra.mk_eq_of_isIsotopic ?_
    have hback : ∀ z, ((a z).map M.diffeo.symm).map M.diffeo = a z := fun z =>
      StatedTangle.map_symm_map M.diffeo (a z)
    rwa [hback, hback] at hiso
  have hunit : ∀ x, IsUnit (c x) := fun x => by
    set n := (a x).numArcs
    have := Bigon.isIsotopic_of_crossing (α := (a x).map M.diffeo.symm)
      (β := Bigon.orientedTangle (fun _ : Fin n => ε x) fun _ => ε x) (hemb x)
      (DiscTangle.isSimple_horizontalArcs _ _ _).1 (hloop x) rfl rfl (hord x)
      (DiscTangle.isPositivelyOrdered_orientedTangle _ _) (hcross x)
      (Bigon.not_sameBoundaryEdge_horizontalArcs _ _ _) (ε := ε x) (hε x)
      fun q => by obtain ⟨i, b⟩ := q; cases b <;> rfl
    simp only [c, StatedSkeinAlgebra.mk_eq_of_isIsotopic this]
    exact BigonSkeinAlgebra.isUnit_apply_orientedTangle χ (fun ε => by rw [hχ, if_pos rfl]) _ _
  refine LinearIndependent.of_comp g.toLinearMap ?_
  have hli := ((AddMonoidAlgebra.basis ℤ R).linearIndependent.comp deg hinj).units_smul
    fun x => (hunit x).unit
  have hfun :
      (g.toLinearMap ∘ fun x : signedMullerBasis S u => id (x : ReducedStatedSkeinAlgebra S u)) =
      (fun x => (hunit x).unit) • (⇑(AddMonoidAlgebra.basis ℤ R) ∘ deg) := by
    funext x
    show g (x : ReducedStatedSkeinAlgebra S u) =
      (hunit x).unit • (AddMonoidAlgebra.basis ℤ R) (deg x)
    rw [hgx, AddMonoidAlgebra.basis_apply, Units.smul_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, IsUnit.unit_spec]
  exact hfun ▸ hli

include e in
/-- Müller's basis of a disc with two marked points on the boundary is linearly independent if an
algebra map of the bigon algebra to the ring takes the arcs to the Kronecker delta. -/
theorem linearIndepOn_signedMullerBasis_bigon (hM : S.BoundaryMarked) (hc : S.marked.card = 2)
    (χ : BigonSkeinAlgebra u →ₐ[R] R)
    (hχ : ∀ ν μ, χ (BigonSkeinAlgebra.arc u ν μ) = if ν = μ then (1 : R) else 0) :
    LinearIndepOn R id (signedMullerBasis S u) := by
  obtain ⟨h, d, hm, hd, ho⟩ := MarkedSurface.exists_bigon_model e hM hc
  exact linearIndepOn_signedMullerBasis_of_bigonModel u ⟨h, d, hm, hd, ho⟩ hM χ hχ

end ReducedStatedSkeinAlgebra

end Canon.Skein

end
