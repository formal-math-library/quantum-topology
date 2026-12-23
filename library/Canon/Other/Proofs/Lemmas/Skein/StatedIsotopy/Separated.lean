import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# Tangles with separated layers

A part of the arcs of a tangle is a tangle. A tangle without loops whose arcs fall into two parts,
one lying everywhere above the other, is isotopic to the stack of the two parts.

## Main results

* `Canon.Skein.StatedTangle.isIsotopic_stack_part`: separated parts are stacked.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The arcs numbered by an injective map form a band. -/
lemma IsTangleBand.part {n m m' : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) {f : Fin m' → Fin m}
    (hf : Function.Injective f) : IsTangleBand (fun i : Fin 0 => i.elim0) fun i => arc (f i) :=
  { loops := (FramedLink.emptyLink thickeningModel (F × ℝ)).isFramedLinkBand
    smooth := fun i => h.smooth (f i)
    injective := fun _ _ s hs t ht e => (h.injective _ _ s hs t ht e).imp (fun e => hf e) id
    disjoint := fun i => i.elim0
    loop_height := fun i => i.elim0
    arc_height := fun i => h.arc_height (f i)
    loop_interior := fun i => i.elim0
    arc_interior := fun i => h.arc_interior (f i)
    end_boundary := fun i => h.end_boundary (f i)
    transverse := fun i => h.transverse (f i)
    independent := fun i => h.independent (f i)
    vertical := fun i => h.vertical (f i)
    heights_ne := fun p q hpq => h.heights_ne (f p.1, p.2) (f q.1, q.2)
      fun e => hpq (Prod.ext (hf (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2) }

/-- The part of a stated tangle made of the arcs numbered by an injective map, with their signs. -/
@[reducible] def StatedTangle.part (α : StatedTangle F) {m : ℕ} (f : Fin m → Fin α.numArcs)
    (hf : Function.Injective f) : StatedTangle F where
  numLoops := 0
  numArcs := m
  loop i := i.elim0
  arc i := α.arc (f i)
  isTangleBand := α.isTangleBand.part hf
  state p := α.state (f p.1, p.2)

/-- The arc `i` passes below the arc `j`: it is the lower one wherever the two lie over one point
of the surface, and so are its ends over a boundary edge that both meet. -/
def Tangle.IsBelow (T : Tangle F) (i j : Fin T.numArcs) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i s).proj.1 = (T.arc j t).proj.1 →
    (T.arc i s).height < (T.arc j t).height) ∧
  ∀ b b', SameBoundaryEdge (T.endPoint (i, b)).proj.1 (T.endPoint (j, b')).proj.1 ∨
    SameBoundaryEdge (T.endPoint (j, b')).proj.1 (T.endPoint (i, b)).proj.1 →
      (T.endPoint (i, b)).height < (T.endPoint (j, b')).height

/-- Arcs moved vertically by one factor and several shifts form a band, when arcs with different
shifts stay at different heights. -/
lemma IsTangleBand.shift {m : ℕ} {arc : Fin m → ℝ → FramedPoint F}
    (h : IsTangleBand (fun i : Fin 0 => i.elim0) arc) {a : ℝ} (b : Fin m → ℝ) (ha : 0 < a)
    (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a + b i ≤ 1)
    (hsep : ∀ i j, b i ≠ b j → (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (arc i s).proj.1 = (arc j t).proj.1 →
          a * (arc i s).height + b i ≠ a * (arc j t).height + b j) ∧
      ∀ c c', SameBoundaryEdge (arc i (endTime c)).proj.1 (arc j (endTime c')).proj.1 →
        a * (arc i (endTime c)).height + b i ≠ a * (arc j (endTime c')).height + b j) :
    IsTangleBand (fun i : Fin 0 => i.elim0) fun i t => Skein.heightMap a (b i) (arc i t) := by
  have hi := fun i => h.heightMap ha (hb i) (hab i)
  refine { loops := (FramedLink.emptyLink thickeningModel (F × ℝ)).isFramedLinkBand
           smooth := fun i => (hi i).smooth i
           injective := fun i j s hs t ht e => ?_
           disjoint := fun i => i.elim0
           loop_height := fun i => i.elim0
           arc_height := fun i => (hi i).arc_height i
           loop_interior := fun i => i.elim0
           arc_interior := fun i => h.arc_interior i
           end_boundary := fun i => h.end_boundary i
           transverse := fun i => (hi i).transverse i
           independent := fun i => (hi i).independent i
           vertical := fun i => (hi i).vertical i
           heights_ne := fun p q hpq he => ?_ }
  · by_cases hbij : b i = b j
    · exact (hi i).injective i j s hs t ht (by rw [hbij] at e ⊢; exact e)
    · exact absurd (congrArg Prod.snd e) ((hsep i j hbij).1 s hs t ht (congrArg Prod.fst e :))
  · by_cases hbij : b p.1 = b q.1
    · have := (hi p.1).heights_ne p q hpq he
      rwa [hbij] at this ⊢
    · exact (hsep _ _ hbij).2 p.2 q.2 he

/-- A tangle without loops is isotopic to the stack of two parts of its arcs, if each arc of the
second passes below each arc of the first. -/
theorem StatedTangle.isIsotopic_stack_part (α : StatedTangle F) (hα : α.numLoops = 0) {m m' : ℕ}
    {f : Fin m → Fin α.numArcs} {g : Fin m' → Fin α.numArcs} (hf : Function.Injective f)
    (hg : Function.Injective g) (hbij : Function.Bijective (Fin.append f g))
    (hsep : ∀ i j, α.IsBelow (g j) (f i)) :
    ((α.part f hf).stack (α.part g hg)).IsIsotopic α := by
  set e : Fin (m + m') → Fin α.numArcs := Fin.append f g with he
  let w : ℝ → ℝ := fun s => Real.smoothTransition s
  let χ : Fin (m + m') → ℝ := Fin.append (fun _ => 1) fun _ => 0
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 + w p.1) / 2 :=
    (contDiff_const.add hw).div_const 2
  have hB : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => χ i * ((1 - w p.1) / 2) := fun i =>
    contDiff_const.mul ((contDiff_const.sub hw).div_const 2)
  refine .rel _ _ ⟨Equiv.ofBijective e hbij, fun _ => false,
    ⟨finCongr hα.symm, fun _ => false, fun i => (i : Fin 0).elim0,
      fun i p => heightMap ((1 + w p.1) / 2) (χ i * ((1 - w p.1) / 2)) (α.arc (e i) p.2),
      fun i => (i : Fin 0).elim0,
      fun i => contMDiffOn_heightMap ((α.isTangleBand.smooth (e i)).comp
        contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2)) hA.contMDiff.contMDiffOn
        (hB i).contMDiff.contMDiffOn,
      fun σ => ?_, fun i => (i : Fin 0).elim0, fun i t _ => ?_, fun i => (i : Fin 0).elim0,
      fun i t _ => ?_⟩, fun i b => ?_⟩
  · have h0 : 0 ≤ w σ := Real.smoothTransition.nonneg σ
    have h1 : w σ ≤ 1 := Real.smoothTransition.le_one σ
    have hχ : ∀ i, χ i = 0 ∨ χ i = 1 := fun i => by
      induction i using Fin.addCases <;> simp [χ]
    have h := (α.isTangleBand.part hbij.injective).shift (a := (1 + w σ) / 2)
      (fun i => χ i * ((1 - w σ) / 2)) (by linarith)
      (fun i => by rcases hχ i with h | h <;> rw [h] <;> linarith)
      (fun i => by rcases hχ i with h | h <;> rw [h] <;> linarith) ?_
    · exact (congrArg (fun l => IsTangleBand l _) (funext fun i => i.elim0)).mp h
    · intro i j hij
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => simp [χ] at hij
        | right j =>
          simp only [χ, he, Fin.append_left, Fin.append_right] at hij ⊢
          refine ⟨fun s hs t ht e => ne_of_gt ?_, fun c c' e => ne_of_gt ?_⟩
          · have := (hsep i j).1 t ht s hs e.symm
            nlinarith
          · have : (α.arc (g j) (endTime c')).height < (α.arc (f i) (endTime c)).height :=
              (hsep i j).2 c' c (.inr e)
            nlinarith
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [χ, he, Fin.append_left, Fin.append_right] at hij ⊢
          refine ⟨fun s hs t ht e => ne_of_lt ?_, fun c c' e => ne_of_lt ?_⟩
          · have := (hsep j i).1 s hs t ht e
            nlinarith
          · have : (α.arc (g i) (endTime c)).height < (α.arc (f j) (endTime c')).height :=
              (hsep j i).2 c c' (.inl e)
            nlinarith
        | right j => simp [χ] at hij
  · induction i using Fin.addCases <;> simp [w, χ, he]
  · simp [w, he, heightMap_one_zero]
  · induction i using Fin.addCases <;> simp [he, stack]

end Canon.Skein
