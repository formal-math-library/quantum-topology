import Canon.Other.Proofs.Lemmas.Skein.Reduced.Homotopic
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Separated
import Canon.Other.Proofs.Lemmas.Skein.Stated.TangleRemoval
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.Homotopic

/-!
# Arcs parallel to a corner split off

When every boundary circle has a marked point, an arc of an embedded diagram with all signs `+`
that is parallel to a corner arc may be put above all the other components at the cost of a unit,
and is then a multiple of the corner arc. So the diagram is a multiple of the product of that
corner arc and a diagram with one arc fewer.

## Main results

* `Canon.Skein.IsCornerChart.exists_smul_cornerArc_mul`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

namespace StatedTangle

variable {P : StatedTangle S.punctured}

/-- A chosen arc of an embedded diagram is, alone, an upright arc. -/
lemma isUprightArc_part (hP : P.toTangle.IsEmbeddedDiagram) (i : Fin P.numArcs) :
    (P.part (fun _ : Fin 1 => i) (injective_of_subsingleton _)).toTangle.IsUprightArc :=
  ⟨rfl, rfl, fun _ t ht => hP.2.1 i t ht,
    fun _ _ hs _ ht e => (hP.2.2.2.2 i i _ hs _ ht e).2⟩

/-- An arc of an embedded diagram with all signs `+` goes on top at the cost of a unit: the class
is a unit times that of the arc alone stacked on the rest. -/
theorem exists_unit_mk_stack_part (hP : P.toTangle.IsEmbeddedDiagram) (hplus : P.IsPlus)
    (i : Fin P.numArcs) :
    ∃ (v : Rˣ) (P' : StatedTangle S.punctured), P'.numArcs < P.numArcs ∧ P'.IsPlus ∧
      StatedSkeinAlgebra.mk S.puncturedOrientation u P = (v : R) •
        StatedSkeinAlgebra.mk S.puncturedOrientation u
          ((P.part (fun _ : Fin 1 => i) (injective_of_subsingleton _)).stack P') := by
  classical
  have := S.secondCountableTopology_carrier
  set A := P.part (fun _ : Fin 1 => i) (injective_of_subsingleton _)
  set q := (Fintype.equivFin {k : Fin P.numArcs // k ≠ i}).symm
  set m := Fintype.card {k : Fin P.numArcs // k ≠ i}
  have hf : Injective fun k => (q k).1 := Subtype.val_injective.comp q.injective
  set P' : StatedTangle S.punctured :=
    { numLoops := P.numLoops
      numArcs := m
      loop := P.loop
      arc := fun k => P.arc (q k).1
      isTangleBand := P.isTangleBand.select (g := id) injective_id hf
      state := fun e => P.state ((q e.1).1, e.2) }
  set γ := A.stack P'
  have hγ : γ.IsPlus := by
    rintro ⟨k, b⟩
    show Fin.append (fun j b => A.state (j, b)) (fun j b => P'.state (j, b)) k b = 1
    induction k using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hplus _
    | right j => rw [Fin.append_right]; exact hplus _
  -- the stack with the numbering of the diagram
  set e : Fin P.numArcs → Fin γ.numArcs := fun k =>
    if h : k = i then Fin.castAdd m (0 : Fin 1) else Fin.natAdd 1 (q.symm ⟨k, h⟩)
  have hei : e i = Fin.castAdd m (0 : Fin 1) := dif_pos rfl
  have hne : ∀ j, e (q j).1 = Fin.natAdd 1 j := fun j => by simp [e, (q j).2]
  have hesurj : Surjective e := fun k => by
    induction k using Fin.addCases with
    | left j => exact ⟨i, hei.trans (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))⟩
    | right j => exact ⟨_, hne j⟩
  have hk' : ∀ k (h : k ≠ i), e k = Fin.natAdd 1 (q.symm ⟨k, h⟩) := fun k h => dif_neg h
  have heinj : Injective e := fun a b hab => by
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · rw [ha, hei, hk' b hb] at hab
      simp [Fin.ext_iff] at hab
      omega
    · rw [hb, hei, hk' a ha] at hab
      simp [Fin.ext_iff] at hab
    · rw [hk' a ha, hk' b hb] at hab
      exact congrArg Subtype.val (q.symm.injective (Fin.natAdd_injective _ _ hab))
  set l : Fin P.numLoops → Fin γ.numLoops := Fin.natAdd 0
  have hlsurj : Surjective l := fun k => by
    induction k using Fin.addCases with
    | left j => exact j.elim0
    | right j => exact ⟨j, rfl⟩
  have hlinj : Injective l := fun a b h => Fin.natAdd_injective _ _ h
  have hband := γ.isTangleBand.select hlinj heinj
  have hloop : ∀ k t, γ.loop (l k) t = heightMap (1 / 2) 0 (P.loop k t) := fun k t => by
    show Fin.append (fun k t => heightMap (1 / 2) (1 / 2) (A.loop k t))
      (fun k t => heightMap (1 / 2) 0 (P.loop k t)) (Fin.natAdd 0 k) t = _
    rw [Fin.append_right]
  have harc : ∀ k t, ∃ b, γ.arc (e k) t = heightMap (1 / 2) b (P.arc k t) := fun k t => by
    show ∃ b, Fin.append (fun k t => heightMap (1 / 2) (1 / 2) (A.arc k t))
      (fun k t => heightMap (1 / 2) 0 (P'.arc k t)) (e k) t = _
    by_cases hk : k = i
    · subst hk
      exact ⟨1 / 2, by rw [hei, Fin.append_left]⟩
    · exact ⟨0, by rw [hk' k hk, Fin.append_right]; simp [P']⟩
  obtain ⟨v, hv⟩ := exists_unit_mk_of_shadow_eq (u := u) hP hband
    (fun k t => by rw [hloop k t]; rfl)
    (fun k t => by
      obtain ⟨c, hc, ev⟩ := hP.1 k t
      exact ⟨1 / 2 * c, by positivity, by rw [hloop k t]; simp [heightMap, ev]; rfl⟩)
    (fun k t _ => by
      obtain ⟨b, hb⟩ := harc k t
      rw [hb]; rfl)
    (fun k t ht => by
      obtain ⟨c, hc, ev⟩ := hP.2.1 k t ht
      obtain ⟨b, hb⟩ := harc k t
      exact ⟨1 / 2 * c, by positivity, by rw [hb]; simp [heightMap, ev]; rfl⟩)
    fun p p' _ _ _ => .inl ((hplus p).trans (hplus p').symm)
  refine ⟨v, P', (Fintype.card_subtype_lt (p := fun k => k ≠ i) (x := i) (not_not.2 rfl)).trans_eq
    (Fintype.card_fin _),
    fun _ => hplus _, hv.trans (congrArg _ (StatedSkeinAlgebra.mk_congr ?_))⟩
  refine isIsotopic_of_statedEnds_eq ?_ ?_
  · show (⋃ k, range (γ.loop (l k))) ∪ (⋃ k, γ.arc (e k) '' Icc 0 1) = γ.support
    rw [hlsurj.iUnion_comp fun k => range (γ.loop k),
      hesurj.iUnion_comp fun k => γ.arc k '' Icc 0 1]
    rfl
  · show range (fun p : Fin P.numArcs × Bool =>
        ((γ.arc (e p.1) (endTime p.2)).proj, P.state p)) = γ.statedEnds
    refine .trans ?_ ((hesurj.prodMap (surjective_id (α := Bool))).range_comp
      fun p : γ.End => ((γ.endPoint p).proj, γ.state p))
    refine congrArg range (funext fun p => ?_)
    show _ = ((γ.arc (e p.1) (endTime p.2)).proj, γ.state (e p.1, p.2))
    rw [hplus p, hγ]

end StatedTangle

namespace IsCornerChart

variable {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}

/-- An embedded diagram with all signs `+` and an arc parallel to the corner arc at a marked point
is a multiple of the product of that corner arc and a tangle with one arc fewer, all signs `+`. -/
theorem exists_smul_cornerArc_mul
    (hm : ∀ z : S.punctured, (𝓡∂ 2).IsBoundaryPoint z → HasMarkedCircle z)
    (hψ : IsCornerChart S p ψ) {P : StatedTangle S.punctured}
    (hP : P.toTangle.IsEmbeddedDiagram) (hplus : P.IsPlus) (i : Fin P.numArcs)
    (hi : P.toTangle.IsParallelToCorner i p) :
    ∃ (c : R) (P' : StatedTangle S.punctured), P'.numArcs < P.numArcs ∧ P'.IsPlus ∧
      ReducedStatedSkeinAlgebra.mk S u P =
        c • (ReducedStatedSkeinAlgebra.mk S u (hψ.cornerArc 1 1) *
          ReducedStatedSkeinAlgebra.mk S u P') := by
  obtain ⟨v, P', hlt, hplus', hv⟩ := StatedTangle.exists_unit_mk_stack_part (u := u) hP hplus i
  set A := P.part (fun _ : Fin 1 => i) (injective_of_subsingleton _)
  obtain ⟨δ, δ', β, j, hβ, hij⟩ := hi
  have hC := hψ.isCornerArc 1 1
  have hCe := hC.isEmbeddedDiagram
  have hCu : (hψ.cornerArc 1 1).toTangle.IsUprightArc :=
    ⟨rfl, rfl, hCe.2.1, fun k _ hs _ ht e => (hCe.2.2.2.2 k k _ hs _ ht e).2⟩
  have hhom : A.toTangle.AreHomotopicArcs (0 : Fin 1) (hψ.cornerArc 1 1).toTangle (0 : Fin 1) :=
    Tangle.AreHomotopicArcs.trans (T := A.toTangle) (i := (0 : Fin 1)) hij
      (hβ.areHomotopicArcs hC j (0 : Fin 1))
  obtain ⟨c, hc⟩ := ReducedStatedSkeinAlgebra.exists_smul_mk_of_areHomotopicArcs (R := R) (u := u)
    hm (StatedTangle.isUprightArc_part hP i) hCu (ε := 1) (fun _ => hplus _)
    (fun q => Bool.cond_self q.2 (1 : ℤˣ)) hhom
  refine ⟨v * c, P', hlt, hplus', ?_⟩
  rw [ReducedStatedSkeinAlgebra.mk, hv, map_smul]
  show (v : R) • ReducedStatedSkeinAlgebra.mk S u (A.stack P') = _
  rw [← ReducedStatedSkeinAlgebra.mk_mul_mk, hc, smul_mul_assoc, smul_smul]

end IsCornerChart

end Canon.Skein

end
