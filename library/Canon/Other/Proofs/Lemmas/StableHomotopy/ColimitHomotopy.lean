import Canon.Other.Proofs.StableHomotopy.SequentialColimit
import Canon.Other.Proofs.Lemmas.StableHomotopy.EqualClasses
import Mathlib.Topology.Separation.Basic

/-!
# Stable homotopy of the colimit of a sequence of closed embeddings

When the transition maps of a sequence of spectra are closed embeddings and the points outside
the image of the first stage are closed, as in T1 spaces or after attaching cells to any spectrum,
a compact subset of a level of the colimit lies in the image of one stage. It follows that each
stable homotopy class of the colimit comes from a stage, and that two classes of stages agree in
the colimit exactly when they agree at some later stage.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology Topology.Homotopy Set

variable {E : ℕ ⥤ Spectrum}

/-- In every level the points of each stage that do not come from the first stage are closed. -/
class HasClosedNewPoints (E : ℕ ⥤ Spectrum) : Prop where
  isClosed_singleton : ∀ i q (x : (E.obj i).space q),
    x ∉ range (transition E (Nat.zero_le i) q) → IsClosed {x}

instance [∀ i q, T1Space ((E.obj i).space q)] : HasClosedNewPoints E :=
  ⟨fun _ _ _ _ => isClosed_singleton⟩

/-- The inclusions of the stages commute with the transition maps. -/
theorem colimitInclusion_transition {i j : ℕ} (h : i ≤ j) (q : ℕ) (x : (E.obj i).space q) :
    (colimitInclusion E j).app q (transition E h q x) = (colimitInclusion E i).app q x :=
  Quotient.sound ⟨j, le_rfl, h, transition_refl E j q _⟩

theorem map_comp_colimitInclusion {i j : ℕ} (h : i ≤ j) :
    E.map (homOfLE h) ≫ colimitInclusion E j = colimitInclusion E i :=
  Hom.ext (funext fun q => ContinuousMap.ext (colimitInclusion_transition h q))

variable (hE : ∀ i q, IsClosedEmbedding (transition E (Nat.le_succ i) q))
include hE

/-- The new points are closed when, in every single step, the points outside the last stage are. -/
theorem hasClosedNewPoints_of_steps (h : ∀ i q (x : (E.obj (i + 1)).space q),
    x ∉ range (transition E (Nat.le_succ i) q) → IsClosed {x}) : HasClosedNewPoints E := by
  refine ⟨fun i q => ?_⟩
  induction i with
  | zero => exact fun x hx => absurd ⟨x, transition_refl _ 0 q x⟩ hx
  | succ i ih =>
    intro x hx
    by_cases hi : x ∈ range (transition E (Nat.le_succ i) q)
    · obtain ⟨y, rfl⟩ := hi
      rw [← image_singleton]
      refine (hE i q).isClosedMap _ (ih y ?_)
      rintro ⟨z, rfl⟩
      exact hx ⟨z, (transition_trans _ (Nat.zero_le i) (Nat.le_succ i) q z).symm⟩
    · exact h i q x hi

/-- All transition maps are closed embeddings when those of single steps are. -/
theorem isClosedEmbedding_transition {i j : ℕ} (h : i ≤ j) (q : ℕ) :
    IsClosedEmbedding (transition E h q) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [funext (transition_refl E i q)]
    exact IsClosedEmbedding.id
  | succ j h ih =>
    rw [← funext (transition_trans E h (Nat.le_succ j) q)]
    exact (hE j q).comp ih

/-- The inclusion of a stage in the colimit is a closed embedding. -/
theorem isClosedEmbedding_colimitInclusion (i q : ℕ) :
    IsClosedEmbedding ((colimitInclusion E i).app q) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (map_continuous _)
    (fun x y e => ?_) fun C hC => ?_
  · obtain ⟨k, hx, _, h⟩ := Quotient.exact (s := colimitSetoid E q) e
    exact (isClosedEmbedding_transition hE hx q).injective h
  · refine isQuotientMap_quotient_mk'.isClosed_preimage.1 (isClosed_sigma_iff.2 fun j => ?_)
    rcases le_total i j with h | h
    · convert (isClosedEmbedding_transition hE h q).isClosedMap C hC using 1
      ext y
      constructor
      · rintro ⟨x, hx, e⟩
        obtain ⟨k, hi, hj, e⟩ := Quotient.exact (s := colimitSetoid E q) e
        refine ⟨x, hx, (isClosedEmbedding_transition hE hj q).injective ?_⟩
        rw [transition_trans]
        exact e
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (colimitInclusion_transition h q x).symm⟩
    · convert hC.preimage (isClosedEmbedding_transition hE h q).continuous using 1
      ext y
      constructor
      · rintro ⟨x, hx, e⟩
        obtain ⟨k, hi, hj, e⟩ := Quotient.exact (s := colimitSetoid E q) e
        have : x = transition E h q y := by
          refine (isClosedEmbedding_transition hE hi q).injective ?_
          rw [transition_trans]
          exact e
        exact Set.mem_preimage.2 (this ▸ hx)
      · exact fun hy => ⟨_, hy, colimitInclusion_transition h q y⟩

variable [HasClosedNewPoints E]

/-- A compact subset of a level of the colimit lies in the image of some stage. -/
theorem exists_subset_range_colimitInclusion {q : ℕ} {K : Set ((sequentialColimit E).space q)}
    (hK : IsCompact K) : ∃ i, K ⊆ range ((colimitInclusion E i).app q) := by
  by_contra! h
  simp only [not_subset] at h
  choose x hxK hx using h
  -- a tail of the chosen points is closed, as it meets each stage in a finite set
  have hcl : ∀ n, IsClosed (x '' Ici n) := fun n => by
    refine isQuotientMap_quotient_mk'.isClosed_preimage.1 (isClosed_sigma_iff.2 fun i => ?_)
    have hf : (Sigma.mk i ⁻¹' (Quotient.mk'' ⁻¹' (x '' Ici n))).Finite := by
      refine Set.Finite.subset (((finite_Iio i).image x).preimage
        ((isClosedEmbedding_colimitInclusion hE i q).injective.injOn)) fun y => ?_
      rintro ⟨m, -, e⟩
      refine ⟨m, show m < i from lt_of_not_ge fun him => hx m ?_, e⟩
      exact ⟨transition E him q y, (colimitInclusion_transition him q y).trans e.symm⟩
    rw [← biUnion_of_singleton (Sigma.mk i ⁻¹' _)]
    refine hf.isClosed_biUnion fun y hy => HasClosedNewPoints.isClosed_singleton i q y ?_
    rintro ⟨z, rfl⟩
    obtain ⟨m, -, e⟩ := hy
    exact hx m ⟨transition E (Nat.zero_le m) q z,
      (colimitInclusion_transition _ q z).trans
        ((colimitInclusion_transition (Nat.zero_le i) q z).symm.trans e.symm)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => x '' Ici n) (fun n => image_mono (Ici_subset_Ici.2 n.le_succ))
    (fun n => (nonempty_Ici).image x)
    (hK.of_isClosed_subset (hcl 0) (image_subset_iff.2 fun m _ => hxK m)) hcl
  induction z using Quotient.inductionOn with
  | _ a =>
    obtain ⟨m, hm, e⟩ := mem_iInter.1 hz a.1
    exact hx m ⟨transition E hm q a.2, (colimitInclusion_transition hm q a.2).trans e.symm⟩

/-- A map of a compact space to a level of the colimit lifts to some later stage. -/
theorem exists_lift_colimit {X : Type*} [TopologicalSpace X] [CompactSpace X] {q : ℕ}
    (f : C(X, (sequentialColimit E).space q)) (i₀ : ℕ) :
    ∃ i, i₀ ≤ i ∧ ∃ g : C(X, (E.obj i).space q),
      ∀ y, (colimitInclusion E i).app q (g y) = f y := by
  obtain ⟨i, hi⟩ := exists_subset_range_colimitInclusion hE (isCompact_range f.continuous)
  choose g hg using fun y => hi ⟨y, rfl⟩
  refine ⟨max i₀ i, le_max_left _ _, ⟨fun y => transition E (le_max_right i₀ i) q (g y), ?_⟩,
    fun y => (colimitInclusion_transition _ q _).trans (hg y)⟩
  have hgc : Continuous g :=
    (isClosedEmbedding_colimitInclusion hE i q).isInducing.continuous_iff.2
      (f.continuous.congr fun y => (hg y).symm)
  exact (map_continuous _).comp hgc

/-- Every class of the stable homotopy of the colimit comes from a stage. -/
theorem exists_stableHomotopyMap_colimitInclusion {k : ℤ}
    (c : (sequentialColimit E).StableHomotopyGroup k) :
    ∃ i a, stableHomotopyMap (colimitInclusion E i) k a = c := by
  induction c using Quot.ind with
  | mk c =>
    obtain ⟨n, m, h, f⟩ := c
    obtain ⟨i, -, g, hg⟩ := exists_lift_colimit hE f.1 0
    refine ⟨i, StableHomotopyGroup.mk ⟨n, m, h, ⟨g, fun y hy => ?_⟩⟩, ?_⟩
    · exact (isClosedEmbedding_colimitInclusion hE i n).injective
        ((hg y).trans ((f.2 y hy).trans ((colimitInclusion E i).map_base n).symm))
    · refine congrArg StableHomotopyGroup.mk (congrArg
        (fun l => (⟨n, m, h, l⟩ : (sequentialColimit E).Representative k)) ?_)
      ext y
      exact hg y

/-- Loops of one stage that are homotopic in the colimit are homotopic at a later stage. -/
theorem exists_homotopic_mapLoop {i n m : ℕ}
    {f g : Ω^ (Fin m) ((E.obj i).space n) ((E.obj i).base n)}
    (H : GenLoop.Homotopic (mapLoop (colimitInclusion E i) f)
      (mapLoop (colimitInclusion E i) g)) :
    ∃ j, ∃ h : i ≤ j, GenLoop.Homotopic (mapLoop (E.map (homOfLE h)) f)
      (mapLoop (E.map (homOfLE h)) g) := by
  obtain ⟨H⟩ := H
  obtain ⟨j, hij, G, hG⟩ := exists_lift_colimit hE H.toContinuousMap i
  have hG' : ∀ p, (colimitInclusion E j).app n (G p) = H p := hG
  have inj := (isClosedEmbedding_colimitInclusion hE j n).injective
  refine ⟨j, hij, ⟨⟨⟨G, fun y => inj ?_, fun y => inj ?_⟩, fun t y hy => inj ?_⟩⟩⟩
  · exact (hG' (0, y)).trans
      ((H.apply_zero y).trans (colimitInclusion_transition hij n (f y)).symm)
  · exact (hG' (1, y)).trans
      ((H.apply_one y).trans (colimitInclusion_transition hij n (g y)).symm)
  · exact ((hG' (t, y)).trans (H.eq_fst t hy)).trans
      (colimitInclusion_transition hij n (f y)).symm

/-- Representatives of one stage that are homotopic in the colimit are homotopic at a later
stage. -/
theorem exists_areHomotopic_map {i : ℕ} {k : ℤ} {a b : (E.obj i).Representative k}
    (H : Representative.AreHomotopic (a.map (colimitInclusion E i))
      (b.map (colimitInclusion E i))) :
    ∃ j, ∃ h : i ≤ j,
      Representative.AreHomotopic (a.map (E.map (homOfLE h))) (b.map (E.map (homOfLE h))) := by
  obtain ⟨n, m, hn, f, g, H, ha, hb⟩ := H
  obtain ⟨na, ma, hna, fa⟩ := a
  obtain ⟨nb, mb, hnb, fb⟩ := b
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj ha
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj (eq_of_heq ha)
  obtain rfl := congrArg PSigma.snd (eq_of_heq ha)
  obtain ⟨rfl, hb⟩ := Sigma.mk.inj hb
  obtain ⟨rfl, hb⟩ := Sigma.mk.inj (eq_of_heq hb)
  obtain rfl := congrArg PSigma.snd (eq_of_heq hb)
  obtain ⟨j, hij, H⟩ := exists_homotopic_mapLoop hE H
  exact ⟨j, hij, _, _, hna, _, _, H, rfl, rfl⟩

/-- Classes of two stages agree in the colimit exactly when they agree at some later stage. -/
theorem stableHomotopyMap_colimitInclusion_eq_iff {i i' : ℕ} {k : ℤ}
    (a : (E.obj i).StableHomotopyGroup k) (b : (E.obj i').StableHomotopyGroup k) :
    stableHomotopyMap (colimitInclusion E i) k a = stableHomotopyMap (colimitInclusion E i') k b ↔
      ∃ (j : ℕ) (h : i ≤ j) (h' : i' ≤ j),
        stableHomotopyMap (E.map (homOfLE h)) k a = stableHomotopyMap (E.map (homOfLE h')) k b := by
  have push : ∀ {l j : ℕ} (h : l ≤ j) (c : (E.obj l).StableHomotopyGroup k),
      stableHomotopyMap (colimitInclusion E j) k (stableHomotopyMap (E.map (homOfLE h)) k c) =
        stableHomotopyMap (colimitInclusion E l) k c := fun h c => by
    rw [← map_comp_colimitInclusion h, stableHomotopyMap_comp]; rfl
  refine ⟨fun e => ?_, fun ⟨j, h, h', e⟩ => by rw [← push h, ← push h', e]⟩
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  let l := max i i'
  let a₁ := Representative.map (E.map (homOfLE (le_max_left i i'))) a
  let b₁ := Representative.map (E.map (homOfLE (le_max_right i i'))) b
  have e₁ : StableHomotopyGroup.mk (a₁.map (colimitInclusion E l)) =
      StableHomotopyGroup.mk (b₁.map (colimitInclusion E l)) :=
    ((push (le_max_left i i') (Quot.mk _ a)).trans e).trans
      (push (le_max_right i i') (Quot.mk _ b)).symm
  obtain ⟨p, p', H⟩ := exists_areHomotopic_of_mk_eq e₁
  rw [← Representative.map_suspendIter (colimitInclusion E l) a₁ p,
    ← Representative.map_suspendIter (colimitInclusion E l) b₁ p'] at H
  obtain ⟨j, hlj, H⟩ := exists_areHomotopic_map hE H
  refine ⟨j, (le_max_left i i').trans hlj, (le_max_right i i').trans hlj, ?_⟩
  have move : ∀ {u : ℕ} (hu : u ≤ l) (c : (E.obj u).Representative k) (p : ℕ),
      stableHomotopyMap (E.map (homOfLE (hu.trans hlj))) k (Quot.mk _ c) =
        StableHomotopyGroup.mk (((c.map (E.map (homOfLE hu))).suspendIter p).map
          (E.map (homOfLE hlj))) := fun hu c p => by
    rw [Representative.map_suspendIter, StableHomotopyGroup.mk_suspendIter,
      Representative.map_map, ← Functor.map_comp, homOfLE_comp]
    rfl
  rw [move (le_max_left i i') a p, move (le_max_right i i') b p']
  obtain ⟨n, m, hn, f, g, H, ha, hb⟩ := H
  rw [ha, hb]
  exact Quot.sound (Step.homotopic hn H)

/-- A map out of the colimit is a stable equivalence when every class comes from a stage and two
classes of a stage with one image agree at a later stage. -/
theorem stableEquivalences_of_stages {F : Spectrum} (g : sequentialColimit E ⟶ F)
    (hs : ∀ k c, ∃ i a, stableHomotopyMap (colimitInclusion E i ≫ g) k a = c)
    (hi : ∀ k i a b, stableHomotopyMap (colimitInclusion E i ≫ g) k a =
      stableHomotopyMap (colimitInclusion E i ≫ g) k b →
      ∃ (j : ℕ) (h : i ≤ j),
        stableHomotopyMap (E.map (homOfLE h)) k a = stableHomotopyMap (E.map (homOfLE h)) k b) :
    stableEquivalences g := fun k => by
  refine ⟨fun x y e => ?_, fun c => ?_⟩
  · obtain ⟨i, a, rfl⟩ := exists_stableHomotopyMap_colimitInclusion hE x
    obtain ⟨i', b, rfl⟩ := exists_stableHomotopyMap_colimitInclusion hE y
    have push : ∀ {u l : ℕ} (h : u ≤ l) (c : (E.obj u).StableHomotopyGroup k),
        stableHomotopyMap (colimitInclusion E l) k (stableHomotopyMap (E.map (homOfLE h)) k c) =
          stableHomotopyMap (colimitInclusion E u) k c := fun h c => by
      rw [← map_comp_colimitInclusion h, stableHomotopyMap_comp]; rfl
    rw [← push (le_max_left i i'), ← push (le_max_right i i')] at e ⊢
    obtain ⟨j, h, h'⟩ := hi k (max i i')
      (stableHomotopyMap (E.map (homOfLE (le_max_left i i'))) k a)
      (stableHomotopyMap (E.map (homOfLE (le_max_right i i'))) k b)
      (by rw [stableHomotopyMap_comp]; exact e)
    exact (stableHomotopyMap_colimitInclusion_eq_iff hE _ _).2 ⟨j, h, h, h'⟩
  · obtain ⟨i, a, rfl⟩ := hs k c
    exact ⟨stableHomotopyMap (colimitInclusion E i) k a, by rw [stableHomotopyMap_comp]; rfl⟩

end Spectrum

end StableHomotopy

end Canon

end
