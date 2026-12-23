/-
The carryings of an automorphism and of the identity to one family of curves.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Count
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Lifts

/-!
# Existence of carryings

The classes of the periods of the walls and their images under an automorphism are finitely many,
so curves in minimal position carry all of them.  An isotopy moves the image of each curve of a
period under a diffeomorphism inducing the automorphism onto the chosen curve of its class, and
its lift gives the homeomorphisms which carry the walls.

## Main results

* `NormalSurfaces.Conjugacy.exists_carrying_of_lift`: the carrying along a lift.
* `NormalSurfaces.Conjugacy.exists_carrying_pair`: the two carryings and their crossings.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]
  [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}
  {ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p} {n : ℕ} {N : Necklace X n}
  {hp : IsCoveringMap p} {m : ℕ} {M : MarkedSurface (m + 1)} {A : AdaptedCover p ψ M}

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A moved wall is over the same points. -/
theorem cover_image_moveBy (x : SurfaceGroup (m + 1)) (V : (N.family hp).Wall) :
    A.cover '' (moveBy ψ x V).1.2 = A.cover '' V.1.2 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(A.deck x)⁻¹ • z, ?_, (A.deck x)⁻¹.2 z⟩
    rw [← map_inv, A.deck_smul, map_inv, map_inv]
    refine (smul_mem_moveWall_iff (F := N.family hp) (ψ (toGenusTwo m x))).1 ?_
    erw [smul_inv_smul]
    exact hz
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, smul_mem_moveBy A x hz, (A.deck x).2 z⟩

variable (per : ∀ V : (N.family hp).Wall, Period A V)

/-- **Carrying along a lift.**  A lift of a diffeomorphism, followed by lifts of isotopies, carries
the walls to any curves of the classes of their periods which are in minimal position. -/
theorem exists_carrying_of_lift {α : MulAut (SurfaceGroup (m + 1))}
    {Φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {H : E ≃ₜ E}
    (hH : ∀ e, A.cover (H e) = Φ (A.cover e))
    (hHα : ∀ x e, H (A.deck x • e) = A.deck (α x) • H e)
    {out : (N.family hp).Wall → (N.family hp).Wall}
    (hout : ∀ (x : SurfaceGroup (m + 1)) V, out (moveBy ψ x V) = out V)
    (hout' : ∀ V, ∃ x : SurfaceGroup (m + 1), moveBy ψ x (out V) = V)
    {cur : (N.family hp).Wall → SimpleClosedCurve (𝓡 2) M.carrier}
    (hcur : ∀ W ∈ range out, M.Carries (cur W) (α • elementClass (per W).elt))
    (hpair : ∀ V W, cur V = cur W ∨ (cur V).IsTransverse (cur W) ∧ (cur V).IsMinimalWith (cur W)) :
    ∃ C : Carrying N hp A α, ∀ V, C.curve V = cur (out V) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  have hK : ∀ W ∈ range out, ∃ K : E ≃ₜ E,
      (∀ g e, K (A.deck g • e) = A.deck g • K e) ∧ ∀ z,
        A.cover (K (H z)) ∈ (cur W).range ↔ A.cover z ∈ A.cover '' W.1.2 := fun W hW => by
    let P := per W
    have hΦ : ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) Φ z) := fun z =>
      (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective
    let c := P.curve.image Φ.contMDiff Φ.injective hΦ
    have hc : M.Carries c (α • elementClass P.elt) := by
      refine ⟨α P.elt, (map_ne_one_iff _ α.injective).2 P.elt_ne_one, rfl, ?_⟩
      have h := A.loopRepresents ⟨fun t => H (P.line (P.turns * t)),
        H.continuous.comp (P.continuous.comp (by fun_prop))⟩ (α P.elt) fun t => by
          show H (P.line (P.turns * (t + 1))) = A.deck (α P.elt) • H (P.line (P.turns * t))
          rw [← hHα, P.smul_line, mul_add, mul_one]
      have e : (fun t => A.cover (H (P.line (P.turns * t)))) = c.toFun :=
        funext fun t => (hH _).trans (congrArg Φ (P.curve_apply t)).symm
      exact e ▸ h
    obtain ⟨G, hG, hG0, hG1⟩ := SimpleClosedCurve.ambientIsotopic_iUnion_of_isHomotopicTo o
      (x := fun _ : Fin 1 => c) (y := fun _ => cur W)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hc.not_null)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hc.isHomotopicTo (hcur W hW)
    simp only [iUnion_const] at hG1
    obtain ⟨K, hKp, hKg⟩ := exists_commuting_lift A.isCoveringMap hG hG0
    refine ⟨K, fun g => hKg (A.deck g), fun z => ?_⟩
    have hr : c.range = Φ '' (A.cover '' W.1.2) := by
      rw [← P.range_line, ← range_comp, ← range_comp]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, rfl⟩
        exact ⟨P.turns * t, (congrArg Φ (P.curve_apply t)).symm⟩
      · rintro _ ⟨u, rfl⟩
        have hk : (P.turns : ℝ) ≠ 0 := by exact_mod_cast P.turns_pos.ne'
        refine ⟨u / P.turns, (congrArg Φ (P.curve_apply _)).trans ?_⟩
        rw [mul_div_cancel₀ _ hk]
        rfl
    rw [hKp, hH, ← hG1, (G 1).injective.mem_set_image, hr]
    exact Φ.injective.mem_set_image
  choose! K hKg hKr using hK
  refine ⟨{
    homeo := fun V => H.trans (K (out V))
    curve := fun V => cur (out V)
    homeo_smul := fun V x e => ?_
    homeo_moveBy := fun x V => by simp only [hout]
    curve_moveBy := fun x V => by simp only [hout]
    cover_mem := fun V z => ?_
    not_null := fun V => (hcur _ (mem_range_self V)).not_null
    minimal := fun V W => hpair _ _ }, fun V => rfl⟩
  · show K (out V) (H (A.deck x • e)) = A.deck (α x) • K (out V) (H e)
    rw [hHα, hKg _ (mem_range_self V)]
  · obtain ⟨x, hx⟩ := hout' V
    have e : A.cover '' V.1.2 = A.cover '' (out V).1.2 := by
      conv_lhs => rw [← hx]
      exact cover_image_moveBy x (out V)
    rw [e]
    exact hKr (out V) (mem_range_self V) z

/-- **The two carryings.**  An automorphism, up to an inner one, and the identity have carryings
whose curves cross no more than the classes of the periods and their images. -/
theorem exists_carrying_pair [NeZero n] (hps : Surjective p) (φ : MulAut (SurfaceGroup (m + 1)))
    {L B : ℕ} (hlen : ∀ V, classLength (elementClass (per V).elt) ≤ L)
    (hinter : ∀ c d : M.Curve, classLength c.1 ≤ L → classLength d.1 ≤ L →
      M.inter (φ • c) d ≤ B) :
    ∃ (z : SurfaceGroup (m + 1)) (C : Carrying N hp A (MulAut.conj z * φ))
      (T : Carrying N hp A 1), ∀ V W, C.curve V = T.curve W ∨
        ((C.curve V).range ∩ (T.curve W).range).Finite ∧
          ((C.curve V).range ∩ (T.curve W).range).ncard ≤ B := by
  classical
  have hm : 0 < m := by have := M.two_le; omega
  obtain ⟨o⟩ := M.nonempty_orientation
  -- orbits
  let R : (N.family hp).Wall → (N.family hp).Wall → Prop := fun V W =>
    ∃ x : SurfaceGroup (m + 1), moveBy ψ x V = W
  have hR : Equivalence R := by
    constructor
    · refine fun V => ⟨1, ?_⟩
      rw [moveBy, map_one, map_one]
      exact moveWall_one (F := N.family hp) V
    · rintro V W ⟨x, rfl⟩
      refine ⟨x⁻¹, ?_⟩
      rw [moveBy, moveBy, map_inv, map_inv]
      exact moveWall_inv_moveWall (F := N.family hp) _ V
    · rintro U V W ⟨x, rfl⟩ ⟨y, rfl⟩
      refine ⟨y * x, ?_⟩
      rw [moveBy, moveBy, moveBy, map_mul, map_mul]
      exact moveWall_mul (F := N.family hp) _ _ U
  let S : Setoid (N.family hp).Wall := ⟨R, hR⟩
  obtain ⟨rep, hrep⟩ := exists_orbit_reps (N := N) (hp := hp) (ψ := ψ) hm hps
  have : Finite (Quotient S) := Finite.of_surjective (fun i => Quotient.mk S (rep i)) fun q => by
    obtain ⟨i, x, hx⟩ := hrep q.out
    exact ⟨i, (Quotient.sound (s := S) ⟨x, hx⟩).trans q.out_eq⟩
  let out : (N.family hp).Wall → (N.family hp).Wall := fun V => (Quotient.mk S V).out
  have hout : ∀ (x : SurfaceGroup (m + 1)) V, out (moveBy ψ x V) = out V := fun x V =>
    (congrArg Quotient.out (Quotient.sound (s := S) ⟨x, rfl⟩)).symm
  have hout' : ∀ V, ∃ x : SurfaceGroup (m + 1), moveBy ψ x (out V) = V := fun V =>
    Quotient.exact (s := S) (Quotient.out_eq _)
  -- the family
  let κ : (N.family hp).Wall → M.Curve := fun V =>
    ⟨elementClass (per V).elt, _, (per V).carries⟩
  have : Fintype (Quotient S) := Fintype.ofFinite _
  let cls : Quotient S × Bool → M.Curve := fun i => bif i.2 then φ • κ i.1.out else κ i.1.out
  set Sc := Finset.univ.image cls
  choose γ hγ using fun i : Fin Sc.card => (Sc.equivFin.symm i).1.2
  obtain ⟨d, hd, hdh⟩ := SimpleClosedCurve.exists_isMinimalFamily o γ fun i => (hγ i).not_null
  let idx : Quotient S × Bool → Fin Sc.card := fun i =>
    Sc.equivFin ⟨cls i, Finset.mem_image_of_mem cls (Finset.mem_univ i)⟩
  let cur : Quotient S × Bool → SimpleClosedCurve (𝓡 2) M.carrier := fun i => d (idx i)
  have hidx : ∀ i, (Sc.equivFin.symm (idx i)).1 = cls i := fun i => by
    rw [Equiv.symm_apply_apply]
  have hcar : ∀ i, M.Carries (cur i) (cls i).1 := fun i =>
    hidx i ▸ (hγ (idx i)).of_isHomotopicTo (hdh (idx i))
  have hpair : ∀ i j, cur i = cur j ∨
      (cur i).IsTransverse (cur j) ∧ (cur i).IsMinimalWith (cur j) := fun i j =>
    (eq_or_ne (idx i) (idx j)).imp (congrArg d) fun h => ⟨hd.transverse h, hd.minimal h⟩
  -- the automorphism
  obtain ⟨g₀, Φ, H, hH, hHβ⟩ := exists_twisted_lift M A.isCoveringMap
    ((A.deck.symm.trans φ).trans A.deck)
  set z := A.deck.symm g₀
  obtain ⟨C, hC⟩ := exists_carrying_of_lift per (α := MulAut.conj z * φ) hH
    (fun x e => by rw [hHβ]; simp [z]) hout hout'
    (cur := fun W => cur (Quotient.mk S W, true)) (by
      rintro _ ⟨V, rfl⟩
      have h := hcar (Quotient.mk S (out V), true)
      simp only [out, Quotient.out_eq] at h ⊢
      rw [mul_smul, conj_smul]
      exact h) fun V W => hpair _ _
  obtain ⟨T, hT⟩ := exists_carrying_of_lift per (α := 1)
    (Φ := Diffeomorph.refl (𝓡 2) M.carrier ∞) (H := Homeomorph.refl E) (fun e => rfl)
    (fun x e => rfl) hout hout'
    (cur := fun W => cur (Quotient.mk S W, false)) (by
      rintro _ ⟨V, rfl⟩
      have h := hcar (Quotient.mk S (out V), false)
      simp only [out, Quotient.out_eq] at h ⊢
      rw [one_smul]
      exact h) fun V W => hpair _ _
  refine ⟨z, C, T, fun V W => ?_⟩
  rw [hC, hT]
  set i : Quotient S × Bool := (Quotient.mk S (out V), true)
  set j : Quotient S × Bool := (Quotient.mk S (out W), false)
  refine (eq_or_ne (idx i) (idx j)).imp (congrArg d) fun h => ?_
  have ht := hd.transverse h
  refine ⟨finite_inter_range o ht, ?_⟩
  rw [← MarkedSurface.inter_eq_ncard (hcar i) (hcar j) ht (hd.minimal h)]
  exact hinter _ _ (hlen _) (hlen _)

end NormalSurfaces.Conjugacy

end
