import Canon.Skein.Torus.Basic


noncomputable section

namespace AnnulusSystem

open Set unitInterval

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {F : Type*} [TopologicalSpace F] (N : AnnulusSystem F)

theorem toFun_injective (k : N.ι) : Function.Injective (N.toFun k) := by
  intro x y h
  have := @N.injective (k, x) (k, y) h
  exact congrArg Prod.snd this

theorem disjoint_range_toFun {k k' : N.ι} (h : k ≠ k') :
    Disjoint (range (N.toFun k)) (range (N.toFun k')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact h (congrArg Prod.fst (@N.injective (k', y) (k, x) hy)).symm

theorem isClosedEmbedding_toFun [T2Space F] (k : N.ι) : Topology.IsClosedEmbedding (N.toFun k) :=
  (N.toFun k).continuous.isClosedEmbedding (N.toFun_injective k)

theorem isClosedEmbedding_core [T2Space F] (k : N.ι) :
    Topology.IsClosedEmbedding
      fun θ : Circle => N.toFun k (θ, ½) := by
  refine Continuous.isClosedEmbedding (by fun_prop) ?_
  intro θ θ' h
  exact congrArg Prod.fst (N.toFun_injective k h)

theorem isClosed_diagram [T2Space F] : IsClosed N.diagram :=
  isClosed_iUnion_of_finite fun k => (N.isClosedEmbedding_core k).isClosed_range

theorem exists_isOpen_inter_range_eq_framing [T2Space F] (k : N.ι) :
    ∃ V : Set F, IsOpen V ∧
      V ∩ range (N.toFun k) =
        N.toFun k '' {x : Circle × I | 1 / 4 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 3 / 4} ∧
      range (fun θ : Circle => N.toFun k (θ, ½)) ⊆
        V ∩ range (N.toFun k) := by
  have hc : Continuous fun x : Circle × I => (x.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hU : IsOpen {x : Circle × I | 1 / 4 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 3 / 4} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  obtain ⟨V, hV, hVU⟩ := (N.isClosedEmbedding_toFun k).isInducing.isOpen_iff.1 hU
  have hEq : V ∩ range (N.toFun k) =
      N.toFun k '' {x : Circle × I | 1 / 4 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 3 / 4} := by
    rw [← hVU, Set.image_preimage_eq_inter_range]
  refine ⟨V, hV, hEq, ?_⟩
  rw [hEq]
  rintro _ ⟨θ, rfl⟩
  exact ⟨(θ, _), ⟨by norm_num, by norm_num⟩, rfl⟩

theorem diagram_eq_of_reparam (N N' : AnnulusSystem F) (e : N'.ι ≃ N.ι)
    (φ : N'.ι → Circle × I → Circle × I)
    (hφ : ∀ k, φ k '' range (fun θ : Circle => (θ, ½)) =
      range (fun θ : Circle => (θ, ½)))
    (h : ∀ k x, N'.toFun k x = N.toFun (e k) (φ k x)) :
    N'.diagram = N.diagram := by
  have key (M : AnnulusSystem F) (k : M.ι) :
      range (fun θ : Circle => M.toFun k (θ, ½)) =
        M.toFun k '' range (fun θ : Circle => (θ, ½)) := by
    rw [← Set.range_comp]; rfl
  have hk (k : N'.ι) :
      range (fun θ : Circle => N'.toFun k (θ, ½)) =
        range (fun θ : Circle => N.toFun (e k) (θ, ½)) := by
    rw [key, key]
    conv_rhs => rw [← hφ k]
    rw [Set.image_image]
    exact Set.image_congr fun x _ => h k x
  unfold diagram
  simp_rw [hk]
  exact e.iSup_comp (g := fun k => range fun θ : Circle =>
    N.toFun k (θ, ½))

theorem blackboard_injective :
    Function.Injective (blackboard : AnnulusSystem F → FramedLink (F × Ioo (-1 : ℝ) 1)) := by
  intro N N' h
  cases N with | mk ι f hf => ?_
  cases N' with | mk ι' f' hf' => ?_
  have hι : ι = ι' := congrArg FramedLink.ι h
  subst hι
  simp only [blackboard] at h
  injection h with _ _ h3
  obtain rfl : f = f' := funext fun k => ContinuousMap.ext fun x => by
    simpa using congrArg (fun g => (g k (x.1, x.2, (0 : I))).1) h3
  congr

end AnnulusSystem

namespace IsBlackboardFraming

open Set

theorem diagram_unique {F : Type*} [TopologicalSpace F] {D D' : Set F}
    {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (h : IsBlackboardFraming D L)
    (h' : IsBlackboardFraming D' L) : D = D' := by
  obtain ⟨N, rfl, hN⟩ := h
  obtain ⟨N', rfl, hN'⟩ := h'
  rw [AnnulusSystem.blackboard_injective (hN.trans hN'.symm)]

end IsBlackboardFraming
