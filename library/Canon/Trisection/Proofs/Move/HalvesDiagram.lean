/-
A Heegaard diagram without crossings of the boundary of the model.
-/
import Canon.Bridge.Proofs.Kuperberg.Realisation
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Halves
import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Trisection.Proofs.Move.DisjointDiscs
import Canon.Trisection.Proofs.Move.SignValue

/-!
# The invariant of the boundary of the model

The two halves of the boundary of the model with `k` handles carry two disjoint complete systems
of meridians, so a Heegaard code without crossings: for the group with two elements the invariant
is `2 ^ k` in either orientation.

## Main results

* `HandleCalculus.exists_isHeegaardDiagram_halves`.
* `HandleCalculus.isKuperbergInvariant_boundary`.
-/

open Set Function Metric Topology Module Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Meridian discs of the handlebody give attaching circles of a piece that is one. -/
theorem isAttachingCircles_of_discs {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H H' : Set M} (e : H ≃ₜ handlebody g)
    (he : ∀ x : H, (x : M) ∈ H' ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g))
    (φ : Fin g → closedBall (0 : ℂ) 1 → ℂ × ℝ)
    (hφ : ∀ i, Continuous (φ i) ∧ Injective (φ i) ∧ (∀ z, φ i z ∈ handlebody g) ∧
      ∀ z, φ i z ∈ frontier (handlebody g) ↔ ‖(z : ℂ)‖ = 1)
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hc : IsConnected (frontier (handlebody g) \ ⋃ i, range (φ i))) :
    IsAttachingCircles H H' fun i (u : Circle) =>
      (e.symm ⟨φ i ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, (hφ i).2.2.1 _⟩ : M) := by
  have hfsub : frontier (handlebody g) ⊆ handlebody g := (isClosed_handlebody g).frontier_subset
  let F : Fin g → closedBall (0 : ℂ) 1 → M := fun i z => e.symm ⟨φ i z, (hφ i).2.2.1 z⟩
  have hemb : ∀ i, IsEmbedding (F i) := fun i => by
    refine (Continuous.isClosedEmbedding ?_ fun z w h => (hφ i).2.1 ?_).isEmbedding
    · exact continuous_subtype_val.comp (e.symm.continuous.comp ((hφ i).1.subtype_mk _))
    · exact congrArg Subtype.val (e.symm.injective (Subtype.ext h))
  let ι : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.codRestrict _ _
  have hmem : ∀ i z, F i z ∈ H' ↔ ‖(z : ℂ)‖ = 1 := fun i z => by
    refine (he _).trans ?_
    rw [e.apply_symm_apply]
    exact (hφ i).2.2.2 z
  have hdF : Pairwise fun i j => Disjoint (range (F i)) (range (F j)) := fun i j hij => by
    show Disjoint _ _
    rw [disjoint_left]
    rintro - ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hd hij) (mem_range_self z)
      ⟨w, congrArg Subtype.val (e.symm.injective (Subtype.ext hw))⟩
  refine ⟨fun i => (hemb i).comp hι, fun i => ?_, fun i j hij => ?_, fun i =>
    ⟨F i, hemb i, ?_, hmem i, fun z u hz => ?_⟩, ?_⟩
  · rintro - ⟨u, rfl⟩
    exact ⟨(e.symm _).2, (hmem i _).2 (Circle.norm_coe u)⟩
  · exact (hdF hij).mono (range_comp_subset_range ι (F i)) (range_comp_subset_range ι (F j))
  · rintro - ⟨z, rfl⟩
    exact (e.symm _).2
  · rw [show z = ι u from Subtype.ext hz]
  · have hset : (H ∩ H') \ (⋃ i, range fun u : Circle => F i (ι u)) =
        Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹'
          (frontier (handlebody g) \ ⋃ i, range (φ i)))) := by
      ext p
      constructor
      · rintro ⟨⟨hp, hp'⟩, hn⟩
        refine ⟨⟨p, hp⟩, ⟨(he ⟨p, hp⟩).1 hp', fun h => hn ?_⟩, rfl⟩
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
        have hz1 : ‖(z : ℂ)‖ = 1 := ((hφ i).2.2.2 z).1 (hz ▸ (he ⟨p, hp⟩).1 hp')
        refine mem_iUnion.2 ⟨i, ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, ?_⟩
        show ((e.symm ⟨φ i z, _⟩ : H) : M) = p
        rw [show (⟨φ i z, (hφ i).2.2.1 z⟩ : handlebody g) = e ⟨p, hp⟩ from Subtype.ext hz,
          e.symm_apply_apply]
      · rintro ⟨⟨x, hx⟩, ⟨h1, h2⟩, rfl⟩
        refine ⟨⟨hx, (he _).2 h1⟩, fun h => h2 ?_⟩
        obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
        refine mem_iUnion.2 ⟨i, ι u, ?_⟩
        rw [← show e.symm ⟨_, (hφ i).2.2.1 (ι u)⟩ = ⟨x, hx⟩ from Subtype.ext hu,
          e.apply_symm_apply]
    show IsConnected ((H ∩ H') \ ⋃ i, range fun u : Circle => F i (ι u))
    rw [hset]
    refine IsConnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← e.image_symm]
    refine IsConnected.image ?_ _ e.symm.continuous.continuousOn
    have hcover : Subtype.val '' (Subtype.val ⁻¹'
        (frontier (handlebody g) \ ⋃ i, range (φ i)) : Set (handlebody g)) =
        frontier (handlebody g) \ ⋃ i, range (φ i) := by
      rw [Subtype.image_preimage_coe, inter_eq_right]
      exact sdiff_subset.trans hfsub
    exact ⟨(Set.image_nonempty.1 (hcover.symm ▸ hc.nonempty)),
      IsInducing.subtypeVal.isPreconnected_image.1 (hcover.symm ▸ hc.isPreconnected)⟩

/-- The halves of the boundary of the model have a Heegaard diagram whose two systems are
disjoint. -/
theorem exists_isHeegaardDiagram_halves (k : ℕ) :
    ∃ α β : Fin k → Circle → frontier (Trisection.model k),
      IsHeegaardDiagram k (Model.half k 1) (Model.half k (-1)) α β ∧
        ∀ i j, Disjoint (range (α i)) (range (β j)) := by
  obtain ⟨hs, -⟩ := Model.isHeegaardSplitting_halves k
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_smoothHandlebody_handlebody k
  obtain ⟨e₁, h1, f1⟩ := Model.exists_homeomorph_half k (one_pow 2 : (1 : ℝ) ^ 2 = 1)
  obtain ⟨e₂, h2, f2⟩ := Model.exists_homeomorph_half k (show (-1 : ℝ) ^ 2 = 1 by norm_num)
  have hzero : ∀ x : frontier (Trisection.model k), (x ∈ Model.half k 1 → (x ∈ Model.half k (-1) ↔
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0)) ∧ (x ∈ Model.half k (-1) → (x ∈ Model.half k 1 ↔
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0)) := fun x => by
    constructor <;> intro h <;>
      simp only [Model.half, mem_ofPred_eq, one_mul, neg_mul, neg_nonneg] at h ⊢ <;>
      exact ⟨fun h' => le_antisymm (by linarith) (by linarith), fun h' => h'.symm ▸ le_rfl⟩
  have ha : ∀ x : Model.half k 1, (x : frontier (Trisection.model k)) ∈ Model.half k (-1) ↔
      ((e₁.trans e₀) x : ℂ × ℝ) ∈ frontier (handlebody k) := fun x =>
    ((hzero x).1 x.2).trans ((f1 x).trans (he₀ _))
  have hb : ∀ x : Model.half k (-1), (x : frontier (Trisection.model k)) ∈ Model.half k 1 ↔
      ((e₂.trans e₀) x : ℂ × ℝ) ∈ frontier (handlebody k) := fun x =>
    ((hzero x).2 x.2).trans ((f2 x).trans (he₀ _))
  obtain ⟨φ, ψ, hφ, hψ, hdφ, hdψ, hdd, hcφ, hcψ⟩ := exists_disjoint_discSystems k
  refine ⟨_, _, isHeegaardDiagram_iff.2 ⟨hs, isAttachingCircles_of_discs _ ha φ hφ hdφ hcφ,
    isAttachingCircles_of_discs _ hb ψ hψ hdψ hcψ⟩, fun i j => ?_⟩
  rw [disjoint_left]
  rintro - ⟨u, rfl⟩ ⟨v, hv⟩
  have heq : ∀ (x : Model.half k 1) (y : Model.half k (-1)),
      (x : frontier (Trisection.model k)) = y → (e₁.trans e₀) x = (e₂.trans e₀) y := fun x y e =>
    by
    exact congrArg e₀ (Subtype.ext ((h1 x).trans ((congrArg
      (fun p : frontier (Trisection.model k) => Model.dropLast (p : EuclideanSpace ℝ (Fin 4)))
        e).trans (h2 y).symm)))
  have h := heq _ _ hv.symm
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h
  exact disjoint_left.1 (hdd i j) (mem_range_self _) ⟨_, (congrArg Subtype.val h).symm⟩

/-- **The invariant of the boundary of the model** for the group with two elements is `2 ^ k`,
whatever the orientation. -/
theorem isKuperbergInvariant_boundary (k : ℕ)
    (o : Canon.ManifoldOrientation (𝓡 3) (PieceSplitting.boundary k).carrier) :
    Canon.IsKuperbergInvariant ℂ (MonoidAlgebra ℂ SignGroup)
      { PieceSplitting.boundary k with orientation := o } ((2 : ℂ) ^ k) := by
  let T : Canon.ClosedOrientedManifold 3 := { PieceSplitting.boundary k with orientation := o }
  have : ConnectedSpace T.carrier := PieceSplitting.connectedSpace_boundary
  obtain ⟨α, β, hd, hdis⟩ := exists_isHeegaardDiagram_halves k
  let e := (PieceSplitting.frontierHomeomorph k).symm
  have hd' := hd.image e
  have hcode : IsHeegaardCode (Manifold.Orientation.ofOther T.orientation) (M := T.carrier)
      (e '' Model.half k 1) (e '' Model.half k (-1)) (fun i => e ∘ α i) (fun j => e ∘ β j)
      (X := Fin 0) (fun _ => []) (fun _ => []) Fin.elim0 := by
    refine ⟨hd', Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun x => x.elim0, fun x => x.elim0,
      fun x => x.elim0, fun i j u v h => ?_, fun i => ⟨List.Pairwise.nil, fun x => x.elim0⟩,
      fun j => ⟨List.Pairwise.nil, fun x => x.elim0⟩⟩
    exact (disjoint_left.1 (hdis i j) ⟨u, rfl⟩ ⟨v, (e.injective h).symm⟩).elim
  have h := hcode.isKuperbergInvariant (k := ℂ) (H := MonoidAlgebra ℂ SignGroup) T
  have hpos : (fun x : Fin 0 => decide ((Fin.elim0 x : ℤˣ) = 1)) = fun x => Fin.elim0 x :=
    funext fun x => x.elim0
  have hcard : (Finset.univ.filter fun u : Fin k → ZMod 2 => ∀ _ : Fin k,
      ∑ p ∈ ([] : List (Fin 0)).toFinset, u (Fin.elim0 p) = 0).card = 2 ^ k := by simp
  rw [hpos, circleContraction_signGroup (fun _ => []) (fun _ => []) _
    ⟨fun _ => List.nodup_nil, fun _ => List.nodup_nil, fun p => p.elim0, fun p => p.elim0⟩
    (idx := fun p => p.elim0) (fun i p => p.elim0), hcard, finrank_signAlgebra, Nat.cast_pow,
    Nat.cast_two, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h
  exact h

end HandleCalculus

end
