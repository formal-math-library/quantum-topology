/-
Tests for the braid group of a surface.
-/
import Canon.Braid.PlaneConfiguration.Sanity
import Canon.Published3.Braid.SurfaceBraid.Sanity
import Canon.Published3.Braid.SurfaceBraidGroup

/-!
# Tests for `SurfaceBraidGroup`

The pure braid group is the fundamental group of the space of configurations of distinct points, in
the plane the library's `Braid.ConfigPureBraidGroup`.
-/

namespace Published3.SurfaceBraidGroup

open unitInterval MulOpposite SurfaceBraid

universe u v

section Configuration

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {P : ι ↪ X}

/-- The points `P i` as a configuration. -/
def base (P : ι ↪ X) : TopCat.configurationSpace ι X := ⟨P, P.injective⟩

/-- A loop of configurations as a pure braid: the strand `i` follows the `i`-th point. -/
def ofLoop (γ : Path (base P) (base P)) : SurfaceBraid P where
  perm := 1
  strand i :=
    { toFun t := (γ t).1 i
      continuous_toFun := (continuous_apply i).comp (continuous_induced_dom.comp γ.continuous)
      source' := by rw [γ.source]; rfl
      target' := by rw [γ.target]; rfl }
  injective t := (γ t).2

variable [T1Space X] [Finite ι]

/-- Loops of configurations are homotopic exactly when their braids are. -/
theorem homotopic_ofLoop {γ γ' : Path (base P) (base P)} :
    (ofLoop γ).Homotopic (ofLoop γ') ↔ γ.Homotopic γ' := by
  constructor
  · rintro ⟨δ, hδ, h0, h1⟩
    have hp : ∀ s, (δ s).perm = 1 := fun s =>
      (perm_eq_of_continuous hδ s 0).trans (congrArg SurfaceBraid.perm h0)
    refine ⟨⟨⟨⟨fun p => ⟨fun i => (δ p.1).strand i p.2, (δ p.1).injective p.2⟩,
      continuous_induced_rng.2 (continuous_pi hδ)⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
    · exact Subtype.ext (funext fun i => congrArg (fun β : SurfaceBraid P => β.strand i t) h0)
    · exact Subtype.ext (funext fun i => congrArg (fun β : SurfaceBraid P => β.strand i t) h1)
    · refine Subtype.ext (funext fun i => ?_)
      rcases ht with rfl | rfl
      · exact ((δ s).strand i).source.trans (congrArg (fun c => c.1 i) γ.source).symm
      · exact ((δ s).strand i).target.trans ((congrArg (fun p => P (p i)) (hp s)).trans
          (congrArg (fun c => c.1 i) γ.target).symm)
  · rintro ⟨H⟩
    refine ⟨fun s => ofLoop (H.eval s), fun i => ?_, congrArg ofLoop H.eval_zero,
      congrArg ofLoop H.eval_one⟩
    exact (continuous_apply i).comp (continuous_induced_dom.comp H.continuous)

/-- The homomorphism from the fundamental group of the space of configurations to the braid group
that sends the class of a loop to the class of its pure braid. -/
noncomputable def ofLoopHom (P : ι ↪ X) :
    (FundamentalGroup (TopCat.configurationSpace ι X) (base P))ᵐᵒᵖ →* SurfaceBraidGroup P where
  toFun g := Quotient.lift (fun γ => mk (ofLoop γ))
    (fun _ _ h => Quotient.sound (homotopic_ofLoop.2 h)) (FundamentalGroup.toPath g.unop)
  map_one' := congrArg mk (SurfaceBraid.ext fun _ _ => rfl)
  map_mul' := by
    rintro ⟨⟨α⟩⟩ ⟨⟨β⟩⟩
    refine congrArg mk (SurfaceBraid.ext fun i t => ?_)
    refine (congrArg (fun c : TopCat.configurationSpace ι X => c.1 i)
      (Path.trans_apply α β t)).trans (Eq.trans ?_ (Path.trans_apply ((ofLoop α).strand i)
        ((ofLoop β).strand i) t).symm)
    split_ifs <;> rfl

/-- The pure braid group is the fundamental group of the space of configurations: the homomorphism
is injective and its image consists of the pure braids. -/
theorem ofLoopHom_injective : Function.Injective (ofLoopHom P) := by
  rintro ⟨⟨α⟩⟩ ⟨⟨β⟩⟩ h
  exact congrArg _ (Quotient.sound (homotopic_ofLoop.1 (Quotient.exact h)))

theorem range_ofLoopHom : (ofLoopHom P).range = pure P := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨⟨γ⟩⟩, rfl⟩
    exact rfl
  · rintro ⟨β⟩ (hβ : β.perm = 1)
    refine ⟨op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ⟨⟨fun t => ⟨fun i => β.strand i t, β.injective t⟩, continuous_induced_rng.2
        (continuous_pi fun i => (β.strand i).continuous)⟩, ?_, ?_⟩)), ?_⟩
    · exact Subtype.ext (funext fun i => (β.strand i).source)
    · exact Subtype.ext (funext fun i => (β.strand i).target.trans (congrArg (fun p => P (p i)) hβ))
    · exact congrArg mk (SurfaceBraid.ext fun _ _ => rfl)

end Configuration

/-! ### The plane -/

/-- The pure braid group of the plane based at the points `1, …, n` is the library's
`Braid.ConfigPureBraidGroup`. -/
theorem exists_mulEquiv_configPureBraidGroup (n : ℕ) :
    Nonempty (Braid.ConfigPureBraidGroup n ≃*
      pure (⟨fun k : Fin n => Braid.slot k, Braid.slot_injective.comp Fin.val_injective⟩ :
        Fin n ↪ ℂ)) :=
  ⟨(MonoidHom.ofInjective (ofLoopHom_injective (P := (⟨fun k : Fin n => Braid.slot k,
    Braid.slot_injective.comp Fin.val_injective⟩ : Fin n ↪ ℂ)))).trans
      (MulEquiv.subgroupCongr range_ofLoopHom)⟩

/-- A full turn of two points of the plane about each other is a pure braid that is not trivial. -/
theorem exists_pure_ne_one :
    ∃ b ∈ pure (⟨fun k : Fin 2 => Braid.slot k, Braid.slot_injective.comp Fin.val_injective⟩ :
      Fin 2 ↪ ℂ), b ≠ 1 := by
  refine ⟨_, range_ofLoopHom.le ⟨op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (Braid.PlaneConfigurationSanity.firstTurn.trans
      Braid.PlaneConfigurationSanity.secondTurn))), rfl⟩, fun h => ?_⟩
  refine Braid.PlaneConfigurationSanity.toBraid_fullTwist_ne_one ?_
  exact (congrArg (Braid.ConfigPureBraidGroup.toBraid 2)
    (ofLoopHom_injective (h.trans (map_one _).symm))).trans (map_one _)

/-- The exchange of two points of the plane is not a pure braid. -/
theorem exists_notMem_pure :
    ∃ b : SurfaceBraidGroup (Fin.valEmbedding.trans Nat.castEmbedding : Fin 2 ↪ ℂ),
      b ∉ pure _ := by
  obtain ⟨β, hβ⟩ := exists_exchange
  exact ⟨mk β, fun h => absurd (Equiv.congr_fun (hβ.symm.trans h) 0) (by decide)⟩

/-- The inverse of the class of a braid is the class of the braid run backwards. -/
theorem inv_mk {X : Type u} [TopologicalSpace X] [T1Space X] {ι : Type v} [Finite ι] {P : ι ↪ X}
    (β : SurfaceBraid P) : (mk β)⁻¹ = mk β.reverse ∧ mk β * mk β.reverse = 1 :=
  ⟨rfl, mul_inv_cancel (mk β)⟩

end Published3.SurfaceBraidGroup
