import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelShape
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SegmentMatching

/-!
# Moving one circle to the front

Up to equivalence the cylinder of a diffeomorphism between one-manifolds is a bijection of their
circles. So a diffeomorphism from a disjoint union to a circle beside `Z` moves a circle of one
of the two parts to the front and the other circles onto `Z`.

## Main results

* `exists_diffeomorph_of_componentsEquiv`: every bijection of circles is realised;
* `IsDiffeoHom.exists_front`: moving one circle to the front;
* `IsDiffeoHom.eq_of_componentCount_le_one`: onto one circle at most there is one cylinder.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

/-- Every bijection between the components of two closed oriented one-manifolds is induced by an
orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_of_componentsEquiv {X Y : ClosedOrientedManifold 1}
    (e : ConnectedComponents X.carrier ≃ ConnectedComponents Y.carrier) :
    ∃ φ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier,
      IsOrientationPreserving X.orientation Y.orientation φ ∧
        ∀ x, ConnectedComponents.mk (φ x) = e (ConnectedComponents.mk x) := by
  obtain ⟨a, ha⟩ := exists_circleFamily X
  obtain ⟨b, hb⟩ : ∃ b : Fin (componentCount X.carrier) → Circle → Y.carrier,
      IsCircleFamily Y b := by
    rw [show componentCount X.carrier = componentCount Y.carrier from Nat.card_congr e]
    exact exists_circleFamily Y
  have h : ∀ i, ∃ j, e (ConnectedComponents.mk (a i 1)) = ConnectedComponents.mk (b j 1) :=
    fun i => by
      obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (e (ConnectedComponents.mk (a i 1)))
      obtain ⟨⟨j, w⟩, rfl⟩ := hb.bijective.2 y
      exact ⟨j, hy.symm.trans ((hb.mk_eq_iff j j w 1).2 rfl)⟩
  choose π hπ using h
  have hinj : Injective π := fun i i' hii => by
    have := (hπ i).trans ((congrArg (fun j => ConnectedComponents.mk (b j 1)) hii).trans
      (hπ i').symm)
    exact (ha.mk_eq_iff i i' 1 1).1 (e.injective this)
  obtain ⟨φ, hφ, he⟩ := ha.exists_diffeomorph hb
    (Equiv.ofBijective π hinj.bijective_of_finite) (fun _ => Diffeomorph.refl _ _ _)
    fun _ => isOrientationPreserving_id _
  refine ⟨φ, hφ, fun x => ?_⟩
  obtain ⟨⟨i, z⟩, rfl⟩ := ha.bijective.2 x
  rw [he, (ha.mk_eq_iff i i z 1).2 rfl, hπ]
  exact (hb.mk_eq_iff _ _ _ _).2 rfl

/-- A bijection of two disjoint unions with the same one-point first part which fixes that point
restricts to the second parts. -/
private theorem exists_equiv_of_apply_inl {α β γ : Type*} [Subsingleton α] (Φ : α ⊕ β ≃ α ⊕ γ)
    (h : ∀ a, Φ (Sum.inl a) = Sum.inl a) : ∃ e : β ≃ γ, ∀ b, Φ (Sum.inr b) = Sum.inr (e b) := by
  have h' : ∀ b, ∃ c, Φ (Sum.inr b) = Sum.inr c := fun b => by
    rcases hb : Φ (Sum.inr b) with a | c
    · exact absurd (Φ.injective (hb.trans (h a).symm)) Sum.inr_ne_inl
    · exact ⟨c, rfl⟩
  choose e he using h'
  refine ⟨Equiv.ofBijective e ⟨fun b b' hb => ?_, fun c => ?_⟩, he⟩
  · exact Sum.inr_injective (Φ.injective ((he b).trans (hb ▸ (he b').symm)))
  · rcases hc : Φ.symm (Sum.inr c) with a | b
    · exact absurd ((Φ.symm_apply_eq.1 hc).trans (h a)) Sum.inr_ne_inl
    · exact ⟨b, Sum.inr_injective ((he b).symm.trans (Φ.symm_apply_eq.1 hc).symm)⟩

/-- One circle of a one-manifold can be moved to the front. -/
private theorem exists_front_circle (A : Bord 1) (x : A.manifold.carrier) :
    ∃ (A' : Bord 1) (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (Bord.circle ⊗ A').manifold.carrier),
      IsOrientationPreserving A.manifold.orientation (Bord.circle ⊗ A').manifold.orientation φ ∧
        ∀ y, ConnectedComponents.mk y = ConnectedComponents.mk x ↔
          ∃ z : Circle, φ y = Sum.inl z := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, componentCount A.manifold.carrier = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.card_pos_iff.2
      ⟨⟨ConnectedComponents.mk x⟩, inferInstance⟩).ne'
  let A' : Bord 1 := circlePower n
  have hc : componentCount (Bord.circle ⊗ A').manifold.carrier = n + 1 :=
    (Labelling.componentCount_sum _ _).trans
      (by rw [componentCount_circle, componentCount_circlePower, add_comm])
  obtain ⟨e₀⟩ : Nonempty (ConnectedComponents A.manifold.carrier ≃
      ConnectedComponents (Bord.circle ⊗ A').manifold.carrier) :=
    Finite.card_eq.1 (hn.trans hc.symm)
  let c : ConnectedComponents (Bord.circle ⊗ A').manifold.carrier :=
    ConnectedComponents.mk (Sum.inl (1 : Circle))
  obtain ⟨φ, hφ, he⟩ := exists_diffeomorph_of_componentsEquiv
    (e₀.trans (Equiv.swap (e₀ (ConnectedComponents.mk x)) c))
  refine ⟨A', φ, hφ, fun y => ⟨fun hy => ?_, fun ⟨z, hz⟩ => ?_⟩⟩
  · have h := he y
    rw [hy, Equiv.trans_apply, Equiv.swap_apply_left] at h
    rcases hφy : φ y with z | w
    · exact ⟨z, rfl⟩
    · rw [hφy] at h
      exact absurd (congrArg (Labelling.sumComponentsEquiv _ _) h) Sum.inr_ne_inl
  · refine (e₀.trans (Equiv.swap (e₀ (ConnectedComponents.mk x)) c)).injective ?_
    rw [← he y, hz]
    refine Eq.trans ?_ (Equiv.swap_apply_left (e₀ (ConnectedComponents.mk x)) c).symm
    exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range continuous_inl)
      |>.subset_connectedComponent (mem_range_self (1 : Circle)) (mem_range_self z))

variable {A B X Y Z : Bord 1}

/-- The components of a disjoint union. -/
theorem componentCount_tensor (X Y : Bord 1) : componentCount (X ⊗ Y).manifold.carrier =
    componentCount X.manifold.carrier + componentCount Y.manifold.carrier :=
  Labelling.componentCount_sum _ _

/-- Cylinders of diffeomorphisms onto at most one circle are equal. -/
theorem IsDiffeoHom.eq_of_componentCount_le_one {f g : X ⟶ Y} (hf : IsDiffeoHom f)
    (hg : IsDiffeoHom g) (h : componentCount Y.manifold.carrier ≤ 1) : f = g := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨ψ, hψ, rfl⟩ := hg
  have := (Finite.card_le_one_iff_subsingleton (α := ConnectedComponents Y.manifold.carrier)).1 h
  exact ofDiffeomorph_eq_of_connectedComponent hφ hψ fun x =>
    ConnectedComponents.coe_eq_coe.1 (Subsingleton.elim _ _)

/-- A one-manifold without circles is the empty one. -/
theorem exists_isDiffeoHom_of_empty (h : componentCount X.manifold.carrier = 0) :
    ∃ e : 𝟙_ (Bord 1) ⟶ X, IsDiffeoHom e := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_componentCount_eq
    (X := (𝟙_ (Bord 1)).manifold) (X' := X.manifold) (componentCount_empty.trans h.symm)
  exact ⟨_, φ, hφ, rfl⟩


/-- A diffeomorphism onto a circle beside `Z` which puts a circle of the first part to the front
does so by moving that circle to the front and the other circles onto `Z`. -/
private theorem exists_front_of_left {φ : (A ⊗ B).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (Bord.circle ⊗ Z).manifold.carrier} (hφ) {x : A.manifold.carrier} {s : Circle}
    (hx : φ (Sum.inl x) = Sum.inl s) :
    ∃ (A' : Bord 1) (a : A ⟶ Bord.circle ⊗ A') (z : A' ⊗ B ⟶ Z),
      IsDiffeoHom a ∧ IsDiffeoHom z ∧
        Bord.ofDiffeomorph φ hφ = (a ▷ B) ≫ (α_ _ _ _).hom ≫ Bord.circle ◁ z := by
  obtain ⟨A', ψ, hψ, hfront⟩ := exists_front_circle A x
  let M := Bord.circle.manifold.carrier
  let eA := Labelling.componentsEquiv ψ.toHomeomorph
  let Φ : ConnectedComponents M ⊕
      ConnectedComponents (A'.manifold.carrier ⊕ B.manifold.carrier) ≃
      ConnectedComponents M ⊕ ConnectedComponents Z.manifold.carrier :=
    (Labelling.sumComponentsEquiv _ _).symm.trans <|
      (Labelling.componentsEquiv (Homeomorph.sumAssoc M A'.manifold.carrier
          B.manifold.carrier).symm).trans <|
        (Labelling.componentsEquiv (ψ.toHomeomorph.sumCongr (Homeomorph.refl _)).symm).trans <|
          (Labelling.componentsEquiv φ.toHomeomorph).trans (Labelling.sumComponentsEquiv _ _)
  have hsub : Subsingleton (ConnectedComponents M) :=
    inferInstanceAs (Subsingleton (ConnectedComponents Circle))
  have hinl : ∀ c, Φ (Sum.inl c) = Sum.inl c := fun c => by
    obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
    have hy : ConnectedComponents.mk (ψ.symm (Sum.inl t)) = ConnectedComponents.mk x :=
      (hfront _).2 ⟨t, ψ.apply_symm_apply _⟩
    have hφy : ConnectedComponents.mk (φ (Sum.inl (ψ.symm (Sum.inl t)))) =
        ConnectedComponents.mk (Sum.inl s : M ⊕ Z.manifold.carrier) := by
      rw [← hx]
      exact congrArg (φ.continuous.comp continuous_inl).connectedComponentsMap hy
    refine (congrArg (Labelling.sumComponentsEquiv M Z.manifold.carrier) hφy).trans ?_
    exact congrArg Sum.inl (Subsingleton.elim _ _)
  obtain ⟨e, he⟩ := exists_equiv_of_apply_inl Φ hinl
  obtain ⟨ζ, hζ, hζe⟩ := exists_diffeomorph_of_componentsEquiv
    (X := (A' ⊗ B).manifold) (Y := Z.manifold) e
  refine ⟨A', Bord.ofDiffeomorph ψ hψ, Bord.ofDiffeomorph ζ hζ, ⟨ψ, hψ, rfl⟩, ⟨ζ, hζ, rfl⟩, ?_⟩
  obtain ⟨τ, hτ, hτe, hpt⟩ : ∃ τ hτ, (Bord.ofDiffeomorph ψ hψ ▷ B) ≫ (α_ _ _ _).hom ≫
      Bord.circle ◁ Bord.ofDiffeomorph ζ hζ = Bord.ofDiffeomorph τ hτ ∧
        ∀ y, τ y = Sum.map id ζ (Equiv.sumAssoc M A'.manifold.carrier B.manifold.carrier
          (Sum.map ψ id y)) :=
    ⟨_, _, (congrArg₂ CategoryStruct.comp (Bord.sumHom_ofDiffeomorph _ _ _ _)
      ((congrArg (CategoryStruct.comp _) (Bord.sumHom_ofDiffeomorph _ _ _ _)).trans
        (Bord.ofDiffeomorph_comp _ _ _ _))).trans (Bord.ofDiffeomorph_comp _ _ _ _), fun _ => rfl⟩
  rw [hτe]
  refine ofDiffeomorph_eq_of_connectedComponent hφ hτ fun y => ConnectedComponents.coe_eq_coe.1 ?_
  apply (Labelling.sumComponentsEquiv M Z.manifold.carrier).injective
  rw [hpt]
  obtain ⟨w, rfl⟩ : ∃ w, y = Sum.map ψ.symm id
      ((Equiv.sumAssoc M A'.manifold.carrier B.manifold.carrier).symm w) :=
    ⟨Equiv.sumAssoc M A'.manifold.carrier B.manifold.carrier (Sum.map ψ id y), by
      rw [Equiv.symm_apply_apply]; cases y <;> simp⟩
  have hu : ∀ u, Sum.map ψ id (Sum.map ψ.symm (id : B.manifold.carrier → _) u) = u := by
    rintro (u | u) <;> simp
  rw [hu, Equiv.apply_symm_apply]
  rcases w with t | w
  · exact hinl (ConnectedComponents.mk t)
  · have h := he (ConnectedComponents.mk w)
    rw [← hζe] at h
    rcases w with w | w <;> exact h

/-- A diffeomorphism from a disjoint union onto a circle beside `Z` moves a circle of one of the
two parts to the front and the other circles onto `Z`. -/
theorem IsDiffeoHom.exists_front {f : A ⊗ B ⟶ Bord.circle ⊗ Z} (hf : IsDiffeoHom f) :
    (∃ (A' : Bord 1) (a : A ⟶ Bord.circle ⊗ A') (z : A' ⊗ B ⟶ Z),
      IsDiffeoHom a ∧ IsDiffeoHom z ∧ f = (a ▷ B) ≫ (α_ _ _ _).hom ≫ Bord.circle ◁ z) ∨
    ∃ (B' : Bord 1) (b : B ⟶ Bord.circle ⊗ B') (z : B' ⊗ A ⟶ Z),
      IsDiffeoHom b ∧ IsDiffeoHom z ∧
        f = (β_ A B).hom ≫ (b ▷ A) ≫ (α_ _ _ _).hom ≫ Bord.circle ◁ z := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨x, hx⟩ : ∃ x, φ x = Sum.inl (1 : Circle) := φ.surjective _
  rcases x with x | x
  · exact .inl (exists_front_of_left hφ hx)
  obtain ⟨χ, hχ, hχe, hχx⟩ : ∃ χ hχ,
      (β_ B A).hom ≫ Bord.ofDiffeomorph φ hφ = Bord.ofDiffeomorph χ hχ ∧
        χ (Sum.inl x) = φ (Sum.inr x) :=
    ⟨_, _, Bord.ofDiffeomorph_comp _ _ _ _, rfl⟩
  obtain ⟨B', b, z, hb, hz, e⟩ := exists_front_of_left hχ (hχx.trans hx)
  refine .inr ⟨B', b, z, hb, hz, ?_⟩
  rw [← e, ← hχe, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

end Canon.TQFT
