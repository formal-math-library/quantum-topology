/-
Tests for the cone on a simplicial set.
-/
import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.Links3.SimplicialSet.Pushout
import Canon.Published3.SimplicialSet.Cone

/-!
# Tests for `Published3.simplicialCone`

* Examples: the cone on a point is an interval, the cone on the empty simplicial set is a point.
* Value: in the cone on an interval two edges go from the first vertex of the base to the cone
  point.  In the join of an interval with a point, which is a triangle, there is only one.
* The cone is the alternative join with a point, with the same base and the same cone point.
* The simplices of the cone: each one comes from the cylinder or lies at the cone point, and only
  the simplices of the end `L × {1}` are identified.
* The base is a copy of `L` that does not hold the cone point.
* The cone contracts to its cone point.
-/

namespace Published3.SimplicialConeSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open simplicialCone

variable {K L M X : SSet.{u}}

/-- The square that defines the cone. -/
lemma isPushout (L : SSet.{u}) : IsPushout (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L)
    (quotientMap L) (const (conePoint L)) := by
  have h := IsPushout.of_hasPushout (ι₁ : L ⟶ L ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from L)
  have e : const (conePoint L) = pushout.inr (ι₁ : L ⟶ L ⊗ Δ[1])
      (stdSimplex.isTerminalObj₀.from L) := by
    rw [← yonedaEquiv_symm_zero]
    exact yonedaEquiv.symm_apply_apply _
  rw [e]
  exact h

instance : Mono (ι₁ : L ⟶ L ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst L)

instance (m : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj m) :=
  inferInstanceAs (Subsingleton (ULift.{u} (m.unop ⟶ ⦋0⦌)))

/-- A constant map sends each vertex to its value. -/
lemma const_app_zero (y : X _⦋0⦌) (a : L _⦋0⦌) : (const y : L ⟶ X).app (op ⦋0⦌) a = y := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  refine (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map g.op y) h).trans ?_
  simp

/-- Every simplex of the cone comes from the cylinder or lies at the cone point. -/
theorem exists_quotientMap_or_conePoint {m : SimplexCategoryᵒᵖ} (z : (simplicialCone L).obj m) :
    (∃ y, (quotientMap L).app m y = z) ∨
      z = (simplicialCone L).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (conePoint L) := by
  obtain h | ⟨y, h⟩ := exists_app_eq_of_isPushout (isPushout L) z
  · exact Or.inl h
  · exact Or.inr h.symm

/-- Two simplices of the cylinder become equal in the cone exactly when they are equal or both lie
in the end `L × {1}`. -/
theorem quotientMap_app_eq_iff {m : SimplexCategoryᵒᵖ} (x y : (L ⊗ Δ[1]).obj m) :
    (quotientMap L).app m x = (quotientMap L).app m y ↔
      x = y ∨ ((∃ a, ι₁.app m a = x) ∧ ∃ b, ι₁.app m b = y) := by
  rw [app_eq_app_iff_of_isPushout (isPushout L)]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨z, w, -, h₁, h₂⟩
    exact ⟨⟨z, h₁.symm⟩, w, h₂.symm⟩
  · rintro ⟨⟨z, h₁⟩, w, h₂⟩
    exact ⟨z, w, Subsingleton.elim _ _, h₁.symm, h₂.symm⟩

/-- A vertex of the cylinder goes to the cone point exactly when it lies in the end `L × {1}`. -/
theorem quotientMap_app_eq_conePoint_iff (x : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    (quotientMap L).app _ x = conePoint L ↔ ∃ a, ι₁.app _ a = x := by
  have h := app_eq_app_iff_of_isPushout' (isPushout L) x (stdSimplex.obj₀Equiv.symm 0)
  rw [const_app_zero] at h
  refine h.trans ⟨fun ⟨z, hz, _⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz, Subsingleton.elim _ _⟩⟩

/-- The two ends of the cylinder are disjoint. -/
lemma ι₁_app_ne_ι₀_app {m : SimplexCategoryᵒᵖ} (x y : L.obj m) : ι₁.app m x ≠ ι₀.app m y := by
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  intro h
  have h' := congrArg (fun z ↦ stdSimplex.asOrderHom z.2 0) h
  exact absurd h' (show ¬ ((1 : Fin 2) = 0) by decide)

/-- The base is a copy of `L`. -/
theorem mono_base (L : SSet.{u}) : Mono (base L) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
  obtain h | ⟨⟨a, h⟩, -⟩ := (quotientMap_app_eq_iff (ι₀.app m x) (ι₀.app m y)).1 h
  · exact congrArg Prod.fst h
  · exact absurd h (ι₁_app_ne_ι₀_app _ _)

/-- The cone point does not lie on the base. -/
theorem base_app_ne_conePoint (x : L _⦋0⦌) : (base L).app _ x ≠ conePoint L := fun h ↦ by
  obtain ⟨a, h⟩ := (quotientMap_app_eq_conePoint_iff (ι₀.app _ x)).1 h
  exact ι₁_app_ne_ι₀_app _ _ h

/-- A map out of the cone is determined by its values on the cylinder and at the cone point. -/
theorem hom_ext {f g : simplicialCone L ⟶ X} (h : quotientMap L ≫ f = quotientMap L ≫ g)
    (h' : f.app _ (conePoint L) = g.app _ (conePoint L)) : f = g := by
  refine (isPushout L).hom_ext h ?_
  rw [const_comp, const_comp, h']

/-- A map out of the cylinder that is constant on the end `L × {1}` gives a map out of the cone. -/
theorem exists_desc (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    ∃ f : simplicialCone L ⟶ X, quotientMap L ≫ f = h ∧ f.app _ (conePoint L) = x := by
  obtain ⟨f, hf, hf'⟩ := (isPushout L).exists_desc h (const x) (by rw [hx, comp_const])
  refine ⟨f, hf, ?_⟩
  have h' := ConcreteCategory.congr_hom (congr_app hf' (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  refine Eq.trans (congrArg (fun z ↦ f.app (op ⦋0⦌) z) ?_) (h'.trans (const_app_zero _ _))
  exact (const_app_zero (L := Δ[0]) (conePoint L) (stdSimplex.obj₀Equiv.symm 0)).symm

/-- The cone on the empty simplicial set is a point. -/
theorem nonempty_iso_of_isEmpty (h : ∀ m, IsEmpty (L.obj m)) :
    Nonempty (simplicialCone L ≅ Δ[0]) := by
  refine ⟨⟨stdSimplex.isTerminalObj₀.from _, const (conePoint L), hom_ext ?_ ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  · ext m x
    exact ((h m).false x.1).elim
  · exact const_app_zero _ _

/-- The cone on a point is an interval, with the point at `0` and the cone point at `1`. -/
theorem exists_iso_stdSimplex_one : ∃ e : simplicialCone (Δ[0] : SSet.{u}) ≅ Δ[1],
    base _ ≫ e.hom = const (stdSimplex.obj₀Equiv.symm 0) ∧
      e.hom.app _ (conePoint _) = stdSimplex.obj₀Equiv.symm 1 := by
  have hs : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = const (stdSimplex.obj₀Equiv.symm 1) := ι₁_snd _
  obtain ⟨f, hq, hp⟩ := exists_desc _ _ hs
  refine ⟨⟨f, lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ quotientMap _,
    hom_ext ?_ ?_, ?_⟩, ?_, hp⟩
  · refine ((reassoc_of% hq) _).trans ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _).symm)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ quotientMap _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp
  · refine (congrArg (fun z ↦ (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) ≫
      quotientMap _).app (op ⦋0⦌) z) hp).trans ?_
    exact (quotientMap_app_eq_conePoint_iff _).2 ⟨stdSimplex.obj₀Equiv.symm 0,
      Prod.ext (Subsingleton.elim _ _) rfl⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq).trans ?_)
    simp
  · exact (Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) hq)

/-- The deformation of the cylinder onto its end `L × {1}`: at time `s` the point `(x, t)` goes to
`(x, max t s)`. -/
noncomputable def push (L : SSet.{u}) : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ L ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ InfinityCat.supSquare)

lemma ι₀_push (L : SSet.{u}) : ι₀ ≫ push L = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [push]
  · simp only [push, Category.assoc, lift_snd, comp_lift_assoc, ι₀_fst_assoc, ι₀_snd,
      Category.id_comp]
    exact InfinityCat.lift_const_zero_supSquare _

lemma ι₁_push (L : SSet.{u}) : ι₁ ≫ push L = fst _ _ ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [push]
  · simp only [push, Category.assoc, lift_snd, comp_lift_assoc, ι₁_fst_assoc, ι₁_snd]
    exact InfinityCat.lift_const_one_supSquare _

lemma ι₁_whiskerRight_push (L : SSet.{u}) : ι₁ ▷ Δ[1] ≫ push L = fst _ _ ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [push]
  · simp only [push, Category.assoc, lift_snd, comp_lift_assoc]
    exact InfinityCat.lift_one_const_supSquare _

/-- In the cone on an interval there are two edges from the vertex `0` of the base to the cone
point, one through the side `{0} × Δ[1]` of the square and one through its diagonal. -/
theorem exists_two_edges : ∃ e e' : (simplicialCone (Δ[1] : SSet.{u})) _⦋1⦌, e ≠ e' ∧
    (simplicialCone Δ[1]).δ 1 e = (base _).app _ (stdSimplex.obj₀Equiv.symm 0) ∧
    (simplicialCone Δ[1]).δ 1 e' = (base _).app _ (stdSimplex.obj₀Equiv.symm 0) ∧
    (simplicialCone Δ[1]).δ 0 e = conePoint _ ∧ (simplicialCone Δ[1]).δ 0 e' = conePoint _ := by
  let i : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (Fin.zero_le _)
  let c : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 0 le_rfl
  have hδ (k : Fin 2) (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :
      (simplicialCone Δ[1]).δ k ((quotientMap _).app _ z) =
        (quotientMap _).app _ ((Δ[1] ⊗ Δ[1] : SSet.{u}).δ k z) := (δ_naturality_apply _ _ _).symm
  have hv (x y : (Δ[1] : SSet.{u}) _⦋0⦌) (h : (x : Fin 1 → Fin 2) 0 = y 0) : x = y := by
    refine SSet.stdSimplex.ext _ _ fun (j : Fin 1) ↦ ?_
    fin_cases j
    exact h
  have h0 (x y : (Δ[1] : SSet.{u}) _⦋0⦌) (h : (y : Fin 1 → Fin 2) 0 = 1) :
      (quotientMap _).app _ ((x, y) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = conePoint _ :=
    (quotientMap_app_eq_conePoint_iff _).2 ⟨x, Prod.ext rfl (hv _ _ h.symm)⟩
  refine ⟨(quotientMap _).app _ (c, i), (quotientMap _).app _ (i, i), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain h | ⟨⟨a, h⟩, -⟩ := (quotientMap_app_eq_iff _ _).1 h
    · exact absurd (congrArg (fun z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌ ↦ (z.1 : Fin 2 → Fin 2) 1) h)
        (show ¬ ((0 : Fin 2) = 1) by decide)
    · exact absurd (congrArg (fun z : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌ ↦ (z.2 : Fin 2 → Fin 2) 0) h)
        (show ¬ ((1 : Fin 2) = 0) by decide)
  · exact (hδ 1 _).trans (congrArg (fun z ↦ (quotientMap _).app (op ⦋0⦌) z)
      (Prod.ext (hv _ _ rfl) (hv _ _ rfl)))
  · exact (hδ 1 _).trans (congrArg (fun z ↦ (quotientMap _).app (op ⦋0⦌) z)
      (Prod.ext (hv _ _ rfl) (hv _ _ rfl)))
  · exact (hδ 0 _).trans (h0 _ _ rfl)
  · exact (hδ 0 _).trans (h0 _ _ rfl)

/-- The two ends of the cylinder in the square that defines the alternative join with a point. -/
noncomputable def joinEnd (L : SSet.{u}) (i : Fin 2) : L ⊗ Δ[0] ⟶ L ⊗ (Δ[1] ⊗ Δ[0]) :=
  lift (fst L Δ[0]) (lift (const ((stdSimplex.obj₀Equiv (n := 1)).symm i)) (snd L Δ[0]))

lemma exists_iso_of_isPushout {J : SSet.{u}} {q : L ⊗ (Δ[1] ⊗ Δ[0]) ⟶ J} {r : L ⨿ Δ[0] ⟶ J}
    (h : IsPushout (coprod.desc (joinEnd L 0) (joinEnd L 1))
      (coprod.map (fst L Δ[0]) (snd L Δ[0])) q r) :
    ∃ e : simplicialCone L ≅ J,
      base L ≫ e.hom = coprod.inl ≫ r ∧ const (conePoint L) ≫ e.hom = coprod.inr ≫ r := by
  let t : L ⊗ Δ[1] ⟶ L ⊗ (Δ[1] ⊗ Δ[0]) := L ◁ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  let u : L ⟶ L ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have e₀ : joinEnd L 0 ≫ q = fst L Δ[0] ≫ coprod.inl ≫ r :=
    (coprod.inl_desc_assoc _ _ _).symm.trans ((congrArg (coprod.inl ≫ ·) h.w).trans
      (coprod.inl_map_assoc _ _ _))
  have e₁ : joinEnd L 1 ≫ q = snd L Δ[0] ≫ coprod.inr ≫ r :=
    (coprod.inr_desc_assoc _ _ _).symm.trans ((congrArg (coprod.inr ≫ ·) h.w).trans
      (coprod.inr_map_assoc _ _ _))
  have h₀ : ι₀ ≫ t ≫ q = coprod.inl ≫ r := congrArg (u ≫ ·) e₀
  have h₁ : ι₁ ≫ t ≫ q = stdSimplex.isTerminalObj₀.from L ≫ coprod.inr ≫ r := congrArg (u ≫ ·) e₁
  let v := (coprod.inr ≫ r).app _ ((stdSimplex.obj₀Equiv (n := 0)).symm 0)
  have hv : const v = coprod.inr ≫ r := by
    rw [← const_comp]
    exact congrArg (· ≫ coprod.inr ≫ r) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))
  obtain ⟨f, hq, hp⟩ : ∃ f : simplicialCone L ⟶ J, quotientMap L ≫ f = t ≫ q ∧
      const (conePoint L) ≫ f = coprod.inr ≫ r := by
    obtain ⟨f, hf, hf'⟩ := exists_desc (t ≫ q) v
      (h₁.trans (congrArg (stdSimplex.isTerminalObj₀.from L ≫ ·) hv.symm))
    exact ⟨f, hf, (const_comp _ _).trans ((congrArg const hf').trans hv)⟩
  obtain ⟨g, hg, hg'⟩ := h.exists_desc ((L ◁ fst _ _) ≫ quotientMap L)
      (coprod.desc (base L) (const (conePoint L))) (by
    refine coprod.hom_ext ?_ ?_
    · refine (coprod.inl_desc_assoc _ _ _).trans (Eq.symm ((coprod.inl_map_assoc _ _ _).trans ?_))
      refine (congrArg (fst L Δ[0] ≫ ·) (coprod.inl_desc _ _)).trans ?_
      rfl
    · refine (coprod.inr_desc_assoc _ _ _).trans (Eq.symm ((coprod.inr_map_assoc _ _ _).trans ?_))
      refine (congrArg (snd L Δ[0] ≫ ·) (coprod.inr_desc _ _)).trans ?_
      exact congrArg (fst L Δ[0] ≫ ·) (isPushout L).w.symm)
  have ht : (L ◁ fst _ _) ≫ t = 𝟙 (L ⊗ (Δ[1] ⊗ Δ[0])) := by
    refine CartesianMonoidalCategory.hom_ext _ _ rfl (CartesianMonoidalCategory.hom_ext _ _ rfl ?_)
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨f, g, (isPushout L).hom_ext ?_ ?_, h.hom_ext ?_ (coprod.hom_ext ?_ ?_)⟩,
    (congrArg (ι₀ ≫ ·) hq).trans h₀, hp⟩
  · exact ((reassoc_of% hq) _).trans (congrArg (t ≫ ·) hg)
  · refine ((reassoc_of% hp) _).trans ((congrArg (coprod.inr ≫ ·) hg').trans ?_)
    exact (coprod.inr_desc _ _).trans (Category.comp_id _).symm
  · refine ((reassoc_of% hg) _).trans ((congrArg ((L ◁ fst _ _) ≫ ·) hq).trans ?_)
    exact ((reassoc_of% ht) _).trans (Category.comp_id _).symm
  · refine (congrArg (coprod.inl ≫ ·) ((reassoc_of% hg') _)).trans ?_
    refine (coprod.inl_desc_assoc _ _ _).trans ?_
    exact (congrArg (ι₀ ≫ ·) hq).trans (h₀.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  · refine (congrArg (coprod.inr ≫ ·) ((reassoc_of% hg') _)).trans ?_
    refine (coprod.inr_desc_assoc _ _ _).trans ?_
    exact hp.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- The cone is the alternative join with a point. -/
theorem exists_iso_fatJoin (L : SSet.{u}) : ∃ e : simplicialCone L ≅ SSet.fatJoin L Δ[0],
    base L ≫ e.hom = coprod.inl ≫ pushout.inr _ _ ∧
      const (conePoint L) ≫ e.hom = coprod.inr ≫ pushout.inr _ _ :=
  exists_iso_of_isPushout (IsPushout.of_hasPushout _ _)

/-- The cone contracts to the cone point. -/
theorem exists_contraction (L : SSet.{u}) :
    ∃ H : simplicialCone L ⊗ Δ[1] ⟶ simplicialCone L,
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = const (conePoint L) := by
  have h := (isPushout L).map (tensorRight Δ[1])
  have e : ι₁ ≫ quotientMap L = const (conePoint L) := (isPushout L).w
  obtain ⟨H, hH, hH'⟩ := h.exists_desc (push L ≫ quotientMap L) (const (conePoint L)) (by
    refine ((reassoc_of% ι₁_whiskerRight_push L) _).trans ?_
    rw [e]
    rfl)
  have hp (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
      H.app (op ⦋0⦌) (conePoint L, t) = conePoint L := by
    have h' := ConcreteCategory.congr_hom (congr_app hH' (op ⦋0⦌))
      ((stdSimplex.obj₀Equiv.symm 0, t) : (Δ[0] ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
    refine Eq.trans (congrArg (fun z ↦ H.app (op ⦋0⦌) (z, t)) ?_) (h'.trans (const_app_zero _ _))
    exact (const_app_zero (L := Δ[0]) (conePoint L) (stdSimplex.obj₀Equiv.symm 0)).symm
  refine ⟨H, hom_ext ?_ (hp _), hom_ext ?_ ((hp _).trans (const_app_zero _ _).symm)⟩
  · refine (congrArg (ι₀ ≫ ·) hH).trans (((reassoc_of% ι₀_push L) _).trans ?_)
    exact (Category.comp_id _).symm
  · refine (congrArg (ι₁ ≫ ·) hH).trans (((reassoc_of% ι₁_push L) _).trans ?_)
    rw [e]
    rfl

end Published3.SimplicialConeSanity
