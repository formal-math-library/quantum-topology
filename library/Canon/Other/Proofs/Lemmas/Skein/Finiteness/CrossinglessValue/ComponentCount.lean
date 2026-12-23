import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Mathlib.Topology.Connected.Basic
import Mathlib.Logic.Relation

/-!
# The number of components of a link made of connected pieces

A link covered by finitely many closed connected pieces has one component for each class of
pieces under the relation of meeting one another.
-/

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A link has as many components as there are classes of meeting sets in a cover of its points
by nonempty closed connected sets. -/
theorem numComponents_eq_card_quot (L : FramedLink I M) {K : Type*} [Finite K] {S : K → Set M}
    (hcl : ∀ k, IsClosed (S k)) (hconn : ∀ k, IsPreconnected (S k))
    (hne : ∀ k, (S k).Nonempty) (hcover : L.image = ⋃ k, S k) :
    L.numComponents = Nat.card (Quot fun a b => (S a ∩ S b).Nonempty) := by
  set r : K → K → Prop := fun a b => (S a ∩ S b).Nonempty
  refine L.numComponents_eq_card (Z := fun q => ⋃ k ∈ {k | Quot.mk r k = q}, S k)
    (fun q => (Set.toFinite _).isClosed_biUnion fun k _ => hcl k)
    (fun q => IsPreconnected.biUnion_of_reflTransGen (fun k _ => hconn k) ?_)
    (fun q => ?_) (fun q q' hq => ?_) ?_
  · intro a ha b hb
    have h := Quot.eqvGen_exact (ha.trans hb.symm)
    clear hb
    induction h with
    | rel x y hxy =>
      exact .single ⟨hxy, ha⟩
    | refl x => exact .refl
    | symm x y hxy ih =>
      have hx : Quot.mk r x = q := (Quot.eqvGen_sound hxy).trans ha
      refine Relation.ReflTransGen.mono ?_ _ _ (Relation.ReflTransGen.swap _ _ (ih hx))
      exact fun i j ⟨hij, hj⟩ => ⟨inter_comm (S j) _ ▸ hij,
        (Quot.sound (r := r) hij).symm.trans hj⟩
    | trans x y z hxy hyz ihxy ihyz =>
      exact (ihxy ha).trans (ihyz ((Quot.eqvGen_sound hxy).symm.trans ha))
  · obtain ⟨k, rfl⟩ := Quot.mk_surjective q
    exact (hne k).mono (subset_biUnion_of_mem (u := S) (show k ∈ {l | Quot.mk r l = _} from rfl))
  · rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx'
    exact hq (ha.symm.trans ((Quot.sound (r := r) ⟨x, hxa, hxb⟩).trans hb))
  · rw [hcover]
    ext x
    simp

end Canon.FramedLink
