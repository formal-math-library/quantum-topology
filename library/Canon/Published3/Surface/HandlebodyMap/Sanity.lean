import Canon.Published3.Surface.HandlebodyMap
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Tests for the map from a surface group to the free group of a handlebody

The map is onto, and its kernel is the normal closure of the curves `bᵢ` that bound discs. It is
injective for the sphere alone. For the torus it is the map of fundamental groups induced by the
inclusion of `S¹ × S¹` into the solid torus `S¹ × D²`.
-/

namespace Published3.HandlebodyMap.Sanity

open commutatorElement

/-- Example. The generator `aᵢ` becomes the basis element `xᵢ`, and `bᵢ` becomes trivial. -/
theorem map_generators (g : ℕ) (i : Fin g) :
    surfaceToHandlebody g (PresentedGroup.of (.inl i)) = FreeGroup.of i ∧
      surfaceToHandlebody g (PresentedGroup.of (.inr i)) = 1 :=
  ⟨PresentedGroup.toGroup.of _, PresentedGroup.toGroup.of _⟩

/-- The homomorphism `xᵢ ↦ aᵢ` from the free group back to the surface group. -/
private def lift (g : ℕ) : FreeGroup (Fin g) →* SurfaceGroup g :=
  FreeGroup.lift fun i => PresentedGroup.of (.inl i)

private theorem surfaceToHandlebody_lift (g : ℕ) (x : FreeGroup (Fin g)) :
    surfaceToHandlebody g (lift g x) = x := by
  have h : (surfaceToHandlebody g).comp (lift g) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by simpa [lift] using (map_generators g i).1
  exact DFunLike.congr_fun h x

/-- Property. The map is onto: every loop of the handlebody can be pushed to its boundary. -/
theorem surjective (g : ℕ) : Function.Surjective (surfaceToHandlebody g) := fun x =>
  ⟨lift g x, surfaceToHandlebody_lift g x⟩

/-- Property. The kernel is the normal closure of the `bᵢ`, as it is by the theorem of Seifert and
van Kampen: the handlebody is the surface with discs glued to the curves `bᵢ` and a ball. -/
theorem ker_eq (g : ℕ) : (surfaceToHandlebody g).ker =
    Subgroup.normalClosure (Set.range fun i : Fin g => (PresentedGroup.of (.inr i))) := by
  set N := Subgroup.normalClosure
    (Set.range fun i : Fin g => (PresentedGroup.of (.inr i) : SurfaceGroup g)) with hN
  refine le_antisymm (fun x hx => ?_) (Subgroup.normalClosure_le_normal ?_)
  · have h : ((QuotientGroup.mk' N).comp (lift g)).comp (surfaceToHandlebody g) =
        QuotientGroup.mk' N := PresentedGroup.ext fun s => by
      rcases s with i | i
      · simp [(map_generators g i).1, lift]
      · rw [MonoidHom.comp_apply, (map_generators g i).2, map_one, eq_comm,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    have hx' := DFunLike.congr_fun h x
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one, eq_comm, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hx'
    exact hx'
  · rintro _ ⟨i, rfl⟩
    exact (map_generators g i).2

/-- Non-example. The map is injective for the sphere alone: for every other surface the curve `b₁`
is essential on the surface and bounds a disc in the handlebody. -/
theorem injective_iff (g : ℕ) : Function.Injective (surfaceToHandlebody g) ↔ g = 0 := by
  constructor
  · intro h
    by_contra hg
    have i : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
    have hb : (PresentedGroup.of (.inr i) : SurfaceGroup g) = 1 :=
      h ((map_generators g i).2.trans (map_one _).symm)
    let f : SurfaceGroup g →* Multiplicative ℤ :=
      PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) <| by
        simp [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
          map_commutatorElement]
    have hf : f (PresentedGroup.of (.inr i)) = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _
    rw [hb, map_one] at hf
    exact absurd (congrArg Multiplicative.toAdd hf) (by simp)
  · rintro rfl
    have h : MonoidHom.id (SurfaceGroup 0) = 1 :=
      PresentedGroup.ext fun x => (Sum.elim Fin.elim0 Fin.elim0 x : _)
    exact fun x y _ => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm

/-- The group of the torus in its standard presentation is `ℤ × ℤ`. -/
private theorem exists_equiv_int_prod : ∃ e : SurfaceGroup 1 ≃* Multiplicative ℤ × Multiplicative ℤ,
    e (PresentedGroup.of (.inl 0)) = (Multiplicative.ofAdd 1, 1) ∧
      e (PresentedGroup.of (.inr 0)) = (1, Multiplicative.ofAdd 1) := by
  let f : SurfaceGroup 1 →* Multiplicative ℤ × Multiplicative ℤ :=
    PresentedGroup.toGroup (f := Sum.elim (fun _ => (Multiplicative.ofAdd 1, 1)) fun _ =>
      (1, Multiplicative.ofAdd 1)) <| by simp [SurfaceGroup.relator, commutatorElement_def]
  have ha : f (PresentedGroup.of (.inl 0)) = (Multiplicative.ofAdd 1, 1) :=
    PresentedGroup.toGroup.of _
  have hb : f (PresentedGroup.of (.inr 0)) = (1, Multiplicative.ofAdd 1) :=
    PresentedGroup.toGroup.of _
  have hc : Commute (PresentedGroup.of (.inl 0) : SurfaceGroup 1) (PresentedGroup.of (.inr 0)) := by
    have h : PresentedGroup.mk {SurfaceGroup.relator 1} (SurfaceGroup.relator 1) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    have e : SurfaceGroup.relator 1 =
        ⁅(FreeGroup.of (.inl 0) : FreeGroup (Fin 1 ⊕ Fin 1)), FreeGroup.of (.inr 0)⁆ := by
      simp [SurfaceGroup.relator]
    rw [← commutatorElement_eq_one_iff_commute]
    rw [congrArg (PresentedGroup.mk {SurfaceGroup.relator 1}) e, map_commutatorElement] at h
    exact h
  let k : Multiplicative ℤ × Multiplicative ℤ →* SurfaceGroup 1 :=
    MonoidHom.noncommCoprod (zpowersHom _ (PresentedGroup.of (.inl 0)))
      (zpowersHom _ (PresentedGroup.of (.inr 0))) fun m n => by
        simpa only [zpowersHom_apply] using hc.zpow_zpow _ _
  have h₁ : k.comp f = MonoidHom.id _ := PresentedGroup.ext fun x => by
    rcases x with i | i
    · obtain rfl := Subsingleton.elim i 0
      rw [MonoidHom.comp_apply, ha]
      simp [k]
    · obtain rfl := Subsingleton.elim i 0
      rw [MonoidHom.comp_apply, hb]
      simp [k]
  have h₂ : f.comp k = MonoidHom.id _ := by
    ext <;> simp [k, ha, hb]
  exact ⟨f.toMulEquiv k h₁ h₂, ha, hb⟩

/-- The inclusion of the unit circle into the closed unit disc. -/
private def toDisc : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨z, by simp [Circle.norm_coe]⟩, by fun_prop⟩

/-- Example. The torus `S¹ × S¹` is the boundary of the solid torus `S¹ × D²`. In some standard
presentation of its fundamental group and for some generator of that of the solid torus, the map is
the one that the inclusion induces. -/
theorem torus_inclusion :
    ∃ (φ : SurfaceGroup 1 ≃* FundamentalGroup (Circle × Circle) (1, 1))
      (ψ : FreeGroup (Fin 1) ≃*
        FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) (1, toDisc 1)),
      ∀ γ, ψ (surfaceToHandlebody 1 γ) =
        FundamentalGroup.map ((ContinuousMap.id Circle).prodMap toDisc) (1, 1) (φ γ) := by
  have := Metric.simplyConnectedSpace_closedBall (0 : ℂ) zero_le_one
  obtain ⟨e, ha, hb⟩ := exists_equiv_int_prod
  let u := FreeGroup.mulEquivIntOfUnique (α := Fin 1)
  have h : u.toMonoidHom.comp (surfaceToHandlebody 1) = (MonoidHom.fst _ _).comp e.toMonoidHom :=
    PresentedGroup.ext fun x => by
      rcases x with i | i
      · obtain rfl := Subsingleton.elim i 0
        simp [(map_generators 1 0).1, ha, u, FreeGroup.mulEquivIntOfUnique,
          FreeGroup.equivIntOfUnique]
      · obtain rfl := Subsingleton.elim i 0
        simp [(map_generators 1 0).2, hb]
  refine ⟨e.trans (FundamentalGroup.torusEquiv 1 1).symm,
    u.trans (FundamentalGroup.circleProdEquiv 1 (toDisc 1)).symm, fun γ => ?_⟩
  apply (FundamentalGroup.circleProdEquiv 1 (toDisc 1)).injective
  have h' := FundamentalGroup.circleProdEquiv_map_torusToCircleProd toDisc 1 1
    ((FundamentalGroup.torusEquiv 1 1).symm (e γ))
  rw [MulEquiv.apply_symm_apply] at h'
  rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun h γ).trans h'.symm

end Published3.HandlebodyMap.Sanity
