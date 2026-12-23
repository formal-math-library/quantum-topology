import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EigenColour

/-!
# Parallels of one component coloured by the two-dimensional module

The block cable of a closed braid that has `j` parallels of one component, each coloured by the
two-dimensional module, and keeps the other components, has the weighted trace of the braid with
that component coloured by the `j`-th power of the module.

## Main results

* `Canon.UnrolledWeightModule.closedTrace_blockCable`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open ADO BraidWord BraidGroup CableFormula

variable {r : ℕ} [r.AtLeastTwo] {κ' : Type}

/-- The numbers of parallels: `j` of the component `K`, one of the others. -/
def parallelCount {N : ℕ} (K : Fin N) (j : ℕ) (i : Fin N) : ℕ :=
  if i = K then j else 1

/-- The colours of the parallels of a component, `j` times the colour of `K` and once that of
another one. -/
def parallelBlock {N : ℕ} (χ : Fin N → κ') (K : Fin N) (j : ℕ) (i : Fin N) : List κ' :=
  List.replicate (parallelCount K j i) (χ i)

/-- The module of a block of parallels is the colour of its component. -/
theorem nonempty_blockColour_iso {N : ℕ} (W : κ' → UnrolledWeightModule r) (χ : Fin N → κ')
    (K : Fin N) (hK : W (χ K) = doublet r) (j : ℕ) (i : Fin N) :
    Nonempty (blockColour (blockUp (parallelBlock χ K j) W) i ≅
      withColour (W ∘ χ) (doubletPower r j) (componentLabel K i)) := by
  have hup : blockUp (parallelBlock χ K j) W i =
      List.replicate (parallelCount K j i) (W (χ i), true) := by
    simp [blockUp, parallelBlock]
  by_cases hi : i = K
  · subst hi
    rw [show componentLabel i i = none by simp [componentLabel]]
    refine ⟨eqToIso (congrArg (endsObject id) (hup.trans ?_))⟩
    simp [parallelCount, upEnds_eq_ofFn, hK]
  · rw [show componentLabel K i = some i by simp [componentLabel, hi]]
    refine ⟨eqToIso (congrArg (endsObject id) (hup.trans ?_)) ≪≫
      tensorListSingletonIso (endObject id)
        ((W (χ i), true) : TangleEnd (UnrolledWeightModule r))⟩
    simp [parallelCount, hi]

/-- **Parallels coloured by the two-dimensional module colour their component by its power.** -/
theorem closedTrace_blockCable {F : SpatialFramedLink} {n m : ℕ} {w : BraidWord (n + 1)}
    {f : Fin (n + 1) → Fin F.numComponents} (h : IsConjugateLabelling w F f)
    (W : κ' → UnrolledWeightModule r) (χ : Fin F.numComponents → κ') (K : Fin F.numComponents)
    (hK : W (χ K) = doublet r) (hlast : f (Fin.last n) ≠ K) (j : ℕ)
    (v : BraidWord (m + 1)) (c₂ : Fin (m + 1) → κ')
    (hflat : List.ofFn c₂ = (List.ofFn (f ∘ Fin.rev)).flatMap (parallelBlock χ K j))
    (hword : (v.map fun a => ((a.1 : ℕ), a.2)) =
      blockWordLetters (fun k => (parallelBlock χ K j k).map (·, true)) (f ∘ Fin.rev)
        (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)))
    (hc₂ : topColours c₂ v = c₂)
    (hw : topColours ((componentLabel K ∘ f) ∘ Fin.rev)
      (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
        (componentLabel K ∘ f) ∘ Fin.rev) :
    closedTrace W v c₂ hc₂ = closedTrace (withColour (W ∘ χ) (doubletPower r j)) _ _ hw := by
  have hhead : parallelBlock χ K j ((f ∘ Fin.rev) 0) = [c₂ 0] := by
    have h1 : parallelBlock χ K j ((f ∘ Fin.rev) 0) = [χ (f (Fin.last n))] := by
      simp [parallelBlock, parallelCount, hlast]
    have h2 := hflat
    rw [List.ofFn_succ, List.ofFn_succ (f := f ∘ Fin.rev), List.flatMap_cons, h1,
      List.singleton_append, List.cons.injEq] at h2
    rw [h1, h2.1]
  rw [← blockWordLetters_congr _ (blockUp (parallelBlock χ K j) W)
    (fun k => by simp [blockUp]) _ _] at hword
  rw [closedTrace_blockWordLetters (parallelBlock χ K j) W v _ (f ∘ Fin.rev) c₂ h.topColours_rev
      hc₂ hflat hword hhead,
    closedTrace_iso (fun i => (nonempty_blockColour_iso W χ K hK j i).some) _ _ h.topColours_rev]
  exact (closedTrace_relabel (withColour (W ∘ χ) (doubletPower r j)) (componentLabel K) _
    (f ∘ Fin.rev) h.topColours_rev hw).symm

end Canon.UnrolledWeightModule
