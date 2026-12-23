import Canon.TangleGeneral.Higher.Proofs.Birth.MovedStage

/-!
# Isotopies agreeing around new boxes

Families pulled back into new boxes see an isotopy only on open sets around the boxes which it
keeps: isotopies equal there pull back alike, with the same paths of planes and values.

## Main results

* `TangleGeneral.Generation.AmbientMove.IsCutInto.spatial`: cuts restrict along maps of vertices.
* `TangleGeneral.Generation.AmbientMove.moveLabelled_congr_of_eqOn`: the two families are equal.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open TangleGeneral.Continuous (Plane markProj changeValue pushLabel)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {k n l : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ}

/-- **Submersive cuts restrict** along maps of vertices. -/
theorem IsCutInto.spatial {φ : AmbientMove 0 (k + n) l} {ρ : PBordSimplex 0 n (k + n) K l}
    {J : ∀ i, IntSimplex (K' i) l}
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (h : φ.IsCutInto ρ J) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (φ.spatial f).IsCutInto (ρ.spatial f) fun i ↦ (J i).spatial f := by
  intro i j x hx hb h₁ h₂
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 fun i ↦ (J i).spatial f
  refine (((φ.moveInto ρ J hJ h).spatial f).cut_submersive i j x ⟨hx, hb⟩ h₁ h₂).congr_inter
    hWo ((hW x).2 hb) ?_
  rw [← Total.image_inter_box _ _ hW, ← Total.image_inter_box _ _ hW]
  exact congrArg (Total.toAmbient '' ·)
    (Set.ext fun y ↦ ⟨fun hy ↦ ⟨hy.1.1, hy.2⟩, fun hy ↦ ⟨⟨hy.1, hy.2⟩, hy.2⟩⟩)

/-- Equal maps of tangent vectors carry labels alike. -/
theorem carriedLabel_followValue_congr (φ φ' : AmbientMove 0 (k + n) l)
    (α : Higher.TwistAction k n V) {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {s : ExtSimplex l}
    (h : φ.backMaps s v = φ'.backMaps s v) (z : Labels.PathSpace (markProj π V)) :
    φ.carriedLabel (φ.followValue α) (v, s) z = φ'.carriedLabel (φ'.followValue α) (v, s) z := by
  have key : ∀ B B' : C(unitInterval, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))), B = B' → ∀ hB h₁ hB' h₁',
        changeValue (fun a ↦ α.act (B 0) a) (pushLabel B hB h₁ z) =
          changeValue (fun a ↦ α.act (B' 0) a) (pushLabel B' hB' h₁' z) := by
    rintro B _ rfl hB h₁ hB' h₁'
    rfl
  exact key _ _ h _ _ _ _

/-- **Isotopies equal around the new boxes pull back alike.** -/
theorem moveLabelled_congr_of_eqOn {φ φ' : AmbientMove 0 (k + n) l}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
    {J : ∀ i, IntSimplex (K' i) l} (α : Higher.TwistAction k n V)
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ.toPBordSimplex J)
    (hJ' : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ'.pullback x).2 ∈ boxFamily ρ.I)
    (hcut' : φ'.IsCutInto ρ.toPBordSimplex J)
    (W : ExtSimplex l → Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))) (hW : ∀ s, IsOpen (W s))
    (hJW : ∀ s v, ((fun j ↦ v (Sum.inr j)), s) ∈ boxFamily J → v ∈ W s)
    (hinv : ∀ s t, ∀ v ∈ W s, φ.toFun s t v ∈ W s)
    (heq : ∀ s t, ∀ v ∈ W s, φ.toFun s t v = φ'.toFun s t v ∧ φ.invFun s t v = φ'.invFun s t v) :
    φ.moveLabelled ρ J hJ hcut (φ.followValue α) =
      φ'.moveLabelled ρ J hJ' hcut' (φ'.followValue α) := by
  have hpb : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → φ.pullback x = φ'.pullback x := by
    intro x hx
    have h : (positionCoords 0 (k + n)).symm (x.1, x.2.1) ∈ W x.2.2 :=
      hJW _ _ hx
    simp only [pullback, (heq x.2.2 1 _ h).1]
  have hM : (φ.moveInto ρ.toPBordSimplex J hJ hcut).M =
      (φ'.moveInto ρ.toPBordSimplex J hJ' hcut').M := Set.ext fun x ↦ by
    refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
    · show φ'.pullback x ∈ ρ.M
      exact (hpb x h.2) ▸ h.1
    · show φ.pullback x ∈ ρ.M
      exact (hpb x h.2).symm ▸ h.1
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl hM) fun q hq hq' ↦ ?_
  have hv : q.1 ∈ W q.2 := hJW _ _ hq.2
  have hB : φ.backMaps q.2 q.1 = φ'.backMaps q.2 q.1 := ContinuousMap.ext fun τ ↦ by
    show fderiv ℝ (φ.invFun q.2 (1 - τ)) (φ.toFun q.2 (1 - τ) q.1) =
      fderiv ℝ (φ'.invFun q.2 (1 - τ)) (φ'.toFun q.2 (1 - τ) q.1)
    rw [← (heq q.2 (1 - τ) q.1 hv).1]
    exact Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((hW q.2).mem_nhds (hinv q.2 (1 - τ) q.1 hv)) fun u hu ↦ (heq q.2 (1 - τ) u hu).2)
  show φ.carriedLabel (φ.followValue α) q _ = φ'.carriedLabel (φ'.followValue α) q _
  rw [ρ.label_congr (q := ⟨(φ.toFun q.2 1 q.1, q.2), φ.mem_fibre_of_pullback hq.1⟩)
    (q' := ⟨(φ'.toFun q.2 1 q.1, q.2), φ'.mem_fibre_of_pullback hq'.1⟩)
    (Prod.ext (heq q.2 1 q.1 hv).1 rfl)]
  exact carriedLabel_followValue_congr φ φ' α hB _

end TangleGeneral.Generation.AmbientMove
