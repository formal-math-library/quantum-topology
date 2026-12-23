import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StateTrace

/-!
# Colouring sums of the centre, over states

The weighted sum over colourings of a closed braid by simples of the centre of a spherical fusion
category is the weighted sum, over colourings of the components by simples of the category and
over states, of the traces in the category of the blocks of the induced half-braidings.

## Main results

* `Canon.DrinfeldCenter.colouringSum_closeUp_eq_sum_states`
-/

open CategoryTheory MonoidalCategory Module Limits

namespace Canon.DrinfeldCenter

attribute [local instance 10000] RibbonCategory.pivotalCategory

open StateSum BraidWord SlicedTangle BraidLine CableFormula InducedLine

universe w v u i

variable {k : Type w} [Field k] [IsAlgClosed k] {A : Type u} [Category.{v} A] [Abelian A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A]
  [PivotalCategory A] [IsFusionCategory k A] [HasFiniteBiproducts A]
  [IsFiniteSemisimpleSpherical k A]
  [IsFusionCategory k (DrinfeldCenter A)] [RibbonCategory (DrinfeldCenter A)]
  [Finite (SimpleClass (DrinfeldCenter A))]
  [∀ W : SimpleClass (DrinfeldCenter A), HasScalarEnd_o k W.rep]

open Classical in
/-- **The colouring sum of a closed braid in the centre as a sum over states.** -/
theorem colouringSum_closeUp_eq_sum_states [IsFiniteSemisimpleSpherical k (DrinfeldCenter A)]
    (hpiv : ∀ X : DrinfeldCenter A,
      (RibbonCategory.pivotalIso X).hom.f = (PivotalCategory.pivotalIso X.1).hom)
    {ι : Type i} [Fintype ι] {s : ι → A} (hs : IsSplittingFamily k s) {u₀ : ι} (e : s u₀ ≅ 𝟙_ A)
    (hu : qdim k (s u₀) = 1) (h1 : 𝟙 (𝟙_ A) ≠ 0) (hδ0 : ∀ i, qdim k (s i) ≠ 0)
    {m n : ℕ} (f : Fin (n + 1) → Fin m) (hf : Function.Surjective f) (w : BraidWord (n + 1))
    (h : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id)) = f ∘ Fin.rev)
    (hcyc : ∀ p q, f p = f q → (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p q)
    (hd : (closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m)) (f ∘ Fin.rev) _
      h)).IsComponentLabelled) :
    colouringSum k (DrinfeldCenter A) _ hd =
      let v := natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))
      let L := List.ofFn (f ∘ Fin.rev)
      ∑ a : Fin m → ι, (∏ l, qdim k (s (a l))) *
        ∑ P : Fin L.length → ι, ∑ j : Fin v.length → ι,
          let moves := stateMoves hs (fun i => PivotalCategory.pivotalIso (s i))
            (fun i => qdim k (s i)) (fun l => s (a l)) v j
          if hj : LineMove.top (mark L (extend u₀ P)) moves = mark L (extend u₀ P) then
            traceScalar k _ (LineMove.act (mark L (extend u₀ P)) moves ≫
              eqToHom (congrArg (tensorList (stateObj s fun l => s (a l))) hj))
          else 0 := by
  dsimp only
  set v := natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))
  set L := List.ofFn (f ∘ Fin.rev)
  have hδ := fun i => rightQuantumTrace_pivotalIso_inv (k := k) (s i)
  have hI := fun a : ι => isInduced_inductionObj hs e (fun i => PivotalCategory.pivotalIso (s i))
    (fun i => qdim k (s i)) (s a) h1 hδ hδ0
    (by rw [hu, one_smul]; exact (catDim_congr e).trans catDim_unit)
  rw [colouringSum_closeUp_eq_sum_induced hpiv hs hu hI f hf w h hcyc hd]
  have htop : top L v = L := (top_ofFn_natLetters _ _).trans (congrArg List.ofFn h)
  have hL : upEnds (f ∘ Fin.rev) = L.map (·, true) := upEnds_eq_map _
  have htop' : top (upEnds (f ∘ Fin.rev)) v = upEnds (f ∘ Fin.rev) := by
    rw [top_natLetters, h]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  let I : Fin m → DrinfeldCenter A := inducedObj hs (fun i => PivotalCategory.pivotalIso (s i))
    (fun i => qdim k (s i)) (fun l => s (a l)) h1 hδ hδ0
  show endScalar k (X := 𝟙_ (DrinfeldCenter A))
      ((closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m)) (f ∘ Fin.rev) _ h)).eval I
        (noCouponMap I)) = _
  rw [endScalar_eval_closeUp I _ _ h htop',
    closedTrace_congr rfl hL rfl htop' (by rw [top_map, htop]),
    closedTrace_map (endObject I) (·, true) htop]
  refine (closedTrace_center (pivotalCategory_ribbon hpiv) I htop).trans
    ((traceScalar_act hs _ _ (fun l => s (a l)) h1 hδ hδ0 u₀ (fun y hy => ?_) htop).trans
      (Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun j _ => ?_))
  · have := add_two_le_of_mem_natLetters hy
    simp [L]
    omega
  · congr

end Canon.DrinfeldCenter
