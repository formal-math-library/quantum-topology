/-
Tests for the maps out of the cone on a simplicial set.
-/
import Canon.Published3.SimplicialSet.Cone.Sanity
import Canon.Published3.SimplicialSet.ConeMap

/-!
# Tests for `Published3.simplicialCone.desc` and `Published3.simplicialCone.map`

* The map given by `h` is `h` on the cylinder, and it is the only map out of the cone that is `h` on
  the cylinder and sends the cone point to `x`.
* Example: an edge gives a map out of the cone on a point that goes from its source to its target.
* A map out of the cylinder that is not constant on the end `L × {1}` gives no map out of the cone:
  the identity of the cylinder on an interval.
* The map of cones induced by `f` is `f` on the bases and keeps the cone point; the cone is a
  functor, and it sends injective maps to injective maps.
* Example: the collapse of an interval to a point induces a map of cones that is not injective.
-/

namespace Published3.SimplicialConeMapSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open simplicialCone SimplicialConeSanity

variable {K L M X : SSet.{u}}

/-- The map given by `h` and `x` is `h` on the cylinder. -/
theorem quotientMap_desc (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    quotientMap L ≫ desc h x hx = h :=
  pushout.inl_desc _ _ _

/-- The map given by `h` and `x` sends the cone point to `x`. -/
theorem desc_app_conePoint (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    (desc h x hx).app _ (conePoint L) = x := by
  have e : pushout.inr (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L) ≫ desc h x hx =
      yonedaEquiv.symm x := pushout.inr_desc _ _ _
  exact (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv e).trans
    (yonedaEquiv.apply_symm_apply x))

/-- The map given by `h` and `x` is the only one that is `h` on the cylinder and sends the cone
point to `x`. -/
theorem eq_desc (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x)
    (f : simplicialCone L ⟶ X) (hf : quotientMap L ≫ f = h) (hf' : f.app _ (conePoint L) = x) :
    f = desc h x hx :=
  hom_ext (hf.trans (quotientMap_desc _ _ _).symm) (hf'.trans (desc_app_conePoint _ _ _).symm)

/-- An edge gives a map out of the cone on a point, from its source to its target. -/
theorem exists_desc_edge (e : X _⦋1⦌) :
    ∃ hx : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm e = const (X.δ 0 e),
      base _ ≫ desc _ _ hx = const (X.δ 1 e) ∧ (desc _ _ hx).app _ (conePoint _) = X.δ 0 e := by
  have h (i : Fin 2) (j : Fin 2) (hij : stdSimplex.obj₀Equiv.symm i =
      (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋0⦌)).symm (SimplexCategory.δ j)) :
      (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ yonedaEquiv.symm e =
        const (X.δ j e) := by
    rw [const_comp, hij]
    rfl
  have h₁ := h 1 0 (SSet.stdSimplex.ext _ _ fun (k : Fin 1) ↦ by fin_cases k; rfl)
  have h₀ := h 0 1 (SSet.stdSimplex.ext _ _ fun (k : Fin 1) ↦ by fin_cases k; rfl)
  exact ⟨h₁, (congrArg (ι₀ ≫ ·) (quotientMap_desc _ _ h₁)).trans h₀, desc_app_conePoint _ _ h₁⟩

/-- The identity of the cylinder on an interval gives no map out of the cone. -/
theorem not_exists_quotientMap_comp_eq_id :
    ¬ ∃ f : simplicialCone (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], quotientMap _ ≫ f = 𝟙 _ := by
  rintro ⟨f, hf⟩
  have h (i : Fin 2) : f.app (op ⦋0⦌) (conePoint _) = ι₁.app _ (stdSimplex.obj₀Equiv.symm i) := by
    refine Eq.trans (congrArg (fun z ↦ f.app (op ⦋0⦌) z)
      ((quotientMap_app_eq_conePoint_iff _).2 ⟨stdSimplex.obj₀Equiv.symm i, rfl⟩).symm) ?_
    exact ConcreteCategory.congr_hom (congr_app hf (op ⦋0⦌)) _
  exact absurd (congrArg (fun z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ ↦ (z.1 : Fin 1 → Fin 2) 0)
    ((h 0).symm.trans (h 1))) (show ¬ ((0 : Fin 2) = 1) by decide)

/-- The map induced by `f` is `f × Δ[1]` on the cylinder. -/
theorem quotientMap_map (f : L ⟶ M) : quotientMap L ≫ map f = f ▷ Δ[1] ≫ quotientMap M :=
  pushout.inl_desc _ _ _

/-- The map induced by `f` is `f` on the base. -/
theorem base_map (f : L ⟶ M) : base L ≫ map f = f ≫ base M :=
  congrArg (ι₀ ≫ ·) (quotientMap_map f)

/-- The map induced by `f` sends the cone point to the cone point. -/
theorem map_app_conePoint (f : L ⟶ M) : (map f).app _ (conePoint L) = conePoint M := by
  have h : pushout.inr (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L) ≫ map f =
      𝟙 _ ≫ pushout.inr _ _ := pushout.inr_desc _ _ _
  exact (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv (h.trans (Category.id_comp _)))

/-- The identity induces the identity. -/
theorem map_id (L : SSet.{u}) : map (𝟙 L) = 𝟙 _ := by
  refine hom_ext ((quotientMap_map _).trans ?_) (map_app_conePoint _)
  rw [id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (f : K ⟶ L) (g : L ⟶ M) : map (f ≫ g) = map f ≫ map g := by
  refine hom_ext ?_ ?_
  · rw [quotientMap_map, comp_whiskerRight, reassoc_of% quotientMap_map f, quotientMap_map,
      Category.assoc]
  · refine (map_app_conePoint _).trans (Eq.symm ?_)
    exact (congrArg (fun z ↦ (map g).app (op ⦋0⦌) z) (map_app_conePoint f)).trans
      (map_app_conePoint g)

/-- An injective map induces an injective map of cones. -/
theorem mono_map (f : L ⟶ M) [Mono f] : Mono (map f) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m ↦ (mono_iff_injective _).2 fun z w h ↦ ?_
  have hf : Function.Injective (f.app m) := (mono_iff_injective _).1 inferInstance
  have hq (y : (L ⊗ Δ[1]).obj m) : (map f).app m ((quotientMap L).app m y) =
      (quotientMap M).app m ((f ▷ Δ[1]).app m y) :=
    ConcreteCategory.congr_hom (congr_app (quotientMap_map f) m) y
  have hend (y : (L ⊗ Δ[1]).obj m) (a : M.obj m) (ha : ι₁.app m a = (f ▷ Δ[1]).app m y) :
      ι₁.app m y.1 = y :=
    Prod.ext rfl (congrArg (fun z : (M ⊗ Δ[1]).obj m ↦ z.2) ha)
  have key (x y : (L ⊗ Δ[1]).obj m) (h : (map f).app m ((quotientMap L).app m x) =
      (map f).app m ((quotientMap L).app m y)) :
      (quotientMap L).app m x = (quotientMap L).app m y := by
    refine (quotientMap_app_eq_iff x y).2 ?_
    obtain h | ⟨⟨a, ha⟩, b, hb⟩ :=
      (quotientMap_app_eq_iff _ _).1 ((hq x).symm.trans (h.trans (hq y)))
    · exact Or.inl (Prod.ext (hf (congrArg (fun z : (M ⊗ Δ[1]).obj m ↦ z.1) h))
        (congrArg (fun z : (M ⊗ Δ[1]).obj m ↦ z.2) h))
    · exact Or.inr ⟨⟨_, hend x a ha⟩, _, hend y b hb⟩
  have hw (a : L.obj m) : (simplicialCone L).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (conePoint L) = (quotientMap L).app m (ι₁.app m a) :=
    (ConcreteCategory.congr_hom (congr_app (isPushout L).w m) a).symm
  obtain ⟨x, rfl⟩ | hz := exists_quotientMap_or_conePoint z <;>
    obtain ⟨y, rfl⟩ | hy := exists_quotientMap_or_conePoint w
  · exact key x y h
  · rw [hy, hw x.1] at h ⊢
    exact key _ _ h
  · rw [hz, hw y.1] at h ⊢
    exact key _ _ h
  · rw [hz, hy]

/-- The collapse of an interval to a point induces a map of cones that is not injective. -/
theorem not_mono_map_from : ¬ Mono (map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) := by
  intro h
  have h' := (NatTrans.mono_iff_mono_app _).1 h (op ⦋0⦌)
  have e : (base _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      (base (Δ[1] : SSet.{u})).app _ (stdSimplex.obj₀Equiv.symm 1) := by
    refine (mono_iff_injective _).1 h' ?_
    have hb (x : (Δ[1] : SSet.{u}) _⦋0⦌) := ConcreteCategory.congr_hom
      (congr_app (base_map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) (op ⦋0⦌)) x
    exact (hb (stdSimplex.obj₀Equiv.symm 0)).trans (hb (stdSimplex.obj₀Equiv.symm 1)).symm
  have e' := (mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app _).1 (mono_base (Δ[1] : SSet.{u})) (op ⦋0⦌)) e
  exact absurd (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (z : Fin 1 → Fin 2) 0) e')
    (show ¬ ((0 : Fin 2) = 1) by decide)

end Published3.SimplicialConeMapSanity
