import Canon.Skein.Cluster.FockGoncharov.ModularGroup.Sanity


noncomputable section

namespace ClusterEnsemble.LatticeSeed.ModularGroupFurtherChecks2

open CategoryTheory

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

omit [DecidableEq I] in
theorem exchangeExponent_eq_iff (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I)
    (n : ℤ) : s.toSeed.exchangeExponent k (Seed.integral_row hk) i = n ↔ s.toSeed.ε k i = n := by
  rw [← s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) i]
  exact Int.cast_inj.symm

theorem mutate_mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    ((s.mutate k hk).mutate k hk).basis i =
      s.basis i + (if i = k then 0 else ⌊s.toSeed.ε i k⌋) • s.basis k := by
  have h1 : ∀ j, (s.mutate k hk).basis j = s.mutationAut k (s.basis j) :=
    fun j => Module.Basis.map_apply _ _ _
  have h2 : ((s.mutate k hk).mutate k hk).basis i =
      (s.mutate k hk).mutationAut k ((s.mutate k hk).basis i) := Module.Basis.map_apply _ _ _
  rw [h2, mutationAut_basis, Sanity.mutate_floor_ε]
  by_cases hi : i = k
  · subst hi
    simp [h1]
  · simp only [if_neg hi, h1, mutationAut_basis, ↓reduceIte, smul_neg]
    rw [← sub_eq_add_neg, add_sub_assoc, ← sub_smul, max_zero_sub_max_neg_zero_eq_self]

theorem form_mutate_mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (a b : I) :
    s.form (((s.mutate k hk).mutate k hk).basis a) (((s.mutate k hk).mutate k hk).basis b) =
      s.form (s.basis a) (s.basis b) := by
  have hm : ∀ i, i ≠ k → ((⌊s.toSeed.ε i k⌋ : ℤ) : ℚ) = s.form (s.basis i) (s.basis k) * s.d k := by
    intro i _
    obtain ⟨n, hn⟩ := s.integral i k fun h => hk h.2
    have he : s.toSeed.ε i k = n := hn
    rw [he, Int.floor_intCast, ← hn]
  have hkk := Sanity.form_basis_self s k
  rw [mutate_mutate_basis, mutate_mutate_basis]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
  by_cases ha : a = k <;> by_cases hb : b = k
  · subst ha; subst hb; simp [hkk]
  · subst ha; simp only [↓reduceIte, if_neg hb, Int.cast_zero, zero_mul, add_zero, hkk, mul_zero]
  · subst hb; simp only [↓reduceIte, if_neg ha, Int.cast_zero, zero_mul, add_zero, hkk,
      mul_zero]
  · simp only [if_neg ha, if_neg hb, hm a ha, hm b hb, hkk, mul_zero, add_zero]
    linear_combination (s.form (s.basis a) (s.basis k) * s.d k) *
      s.form_skew (s.basis k) (s.basis b)

theorem exists_iso_mutate_mutate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    ∃ e : ((s.mutate k hk).mutate k hk).Iso s, e.σ = 1 :=
  ⟨{ σ := 1
     frozen_iff := fun _ => Iff.rfl
     d_eq := fun _ => rfl
     form_eq := fun a b => (form_mutate_mutate_basis s k hk a b).symm }, rfl⟩

omit [DecidableEq I] in
theorem exists_iso_symm {s t : LatticeSeed I Λ} (e : s.Iso t) : ∃ e' : t.Iso s, e'.σ = e.σ⁻¹ :=
  ⟨{ σ := e.σ⁻¹
     frozen_iff := fun a => by simpa using (e.frozen_iff (e.σ⁻¹ a)).symm
     d_eq := fun a => by simpa using (e.d_eq (e.σ⁻¹ a)).symm
     form_eq := fun a b => by simpa using (e.form_eq (e.σ⁻¹ a) (e.σ⁻¹ b)).symm }, rfl⟩

theorem nonempty_reverse {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    Nonempty (t.ClusterTransformation s) := by
  induction c with
  | nil => exact ⟨Quiver.Path.nil⟩
  | @cons b u c e ih =>
    obtain ⟨d⟩ := ih
    have r : Nonempty (u.ClusterTransformation b) := by
      cases e with
      | mutate k hk =>
        obtain ⟨e', -⟩ := exists_iso_mutate_mutate b k hk
        exact ⟨(Quiver.Path.nil.cons (ClusterStep.mutate (s := b.mutate k hk) k hk :
          b.mutate k hk ⟶ (b.mutate k hk).mutate k hk)).cons
          (ClusterStep.iso e' : (b.mutate k hk).mutate k hk ⟶ b)⟩
      | iso e =>
        obtain ⟨e', -⟩ := exists_iso_symm e
        exact ⟨Quiver.Path.nil.cons (ClusterStep.iso e' : u ⟶ b)⟩
    obtain ⟨r⟩ := r
    exact ⟨r.comp d⟩

theorem reachable_equivalence :
    Equivalence fun s t : LatticeSeed I Λ => Nonempty (s.ClusterTransformation t) :=
  ⟨fun _ => ⟨Quiver.Path.nil⟩, fun ⟨c⟩ => nonempty_reverse c, fun ⟨c⟩ ⟨d⟩ => ⟨c.comp d⟩⟩

theorem mem_component_iff (s t : LatticeSeed I Λ) :
    (CategoryTheory.ConnectedComponents.mk (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ)).objectProperty
      ⟨⟨t⟩⟩ ↔
      Nonempty (s.ClusterTransformation t) := by
  constructor
  · intro h
    let R := fun s t : LatticeSeed I Λ => Nonempty (s.ClusterTransformation t)
    let φ : LatticeSeed I Λ ⥤q Discrete (Quot R) :=
      { obj := fun v => ⟨Quot.mk _ v⟩
        map := fun e => eqToHom (congrArg Discrete.mk (Quot.sound ⟨Quiver.Path.nil.cons e⟩)) }
    let _ : Groupoid (Discrete (Quot R)) := { inv := fun g => ⟨⟨g.1.1.symm⟩⟩ }
    let F : ClusterModularGroupoid I Λ ⥤ Discrete (Quot R) :=
      CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift (V' := Discrete (Quot R)) φ)
        fun _ _ _ _ _ => Subsingleton.elim _ _
    have hz : Zigzag (⟨⟨t⟩⟩ : ClusterModularGroupoid I Λ) ⟨⟨s⟩⟩ := Quotient.exact h
    have key : ∀ X Y : ClusterModularGroupoid I Λ, Zigzag X Y → F.obj X = F.obj Y := by
      intro X Y hXY
      induction hXY with
      | refl => rfl
      | tail _ hst ih =>
        rw [ih]
        rcases hst with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · exact Discrete.ext (Discrete.eq_of_hom (F.map f))
        · exact (Discrete.ext (Discrete.eq_of_hom (F.map f))).symm
    have h2 : Quot.mk R t = Quot.mk R s := congrArg Discrete.as (key _ _ hz)
    exact reachable_equivalence.symm (reachable_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h2))
  · rintro ⟨c⟩
    have f : (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ) ⟶ ⟨⟨t⟩⟩ :=
      (CategoryTheory.Quotient.functor _).map (composePath ((Quiver.FreeGroupoid.of _).mapPath c))
    exact Quot.sound (Zigzag.of_inv f)

theorem class_comp {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (d : t.ClusterTransformation u) :
    ((CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath (c.comp d))) :
        (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ) ⟶ ⟨⟨u⟩⟩) =
      (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
        (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) ≫
      (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
        (composePath ((Quiver.FreeGroupoid.of _).mapPath d)) := by
  rw [Prefunctor.mapPath_comp]
  erw [CategoryTheory.composePath_comp]
  exact (CategoryTheory.Quotient.functor _).map_comp _ _

theorem class_single {s t : LatticeSeed I Λ} (e : s ⟶ t) :
    ((CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath
        (Quiver.Path.nil.cons e : s.ClusterTransformation t))) :
        (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ) ⟶ ⟨⟨t⟩⟩) =
      (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
        ((Quiver.FreeGroupoid.of _).map e) := by
  rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
  exact congrArg _ (CategoryTheory.composePath_toPath _)

theorem exists_step_inverse {s t : LatticeSeed I Λ} (e : s ⟶ t) :
    ∃ r : t.ClusterTransformation s,
      ClusterTransformation.IsTrivial ((Quiver.Path.nil.cons e).comp r) := by
  cases e with
  | mutate k hk =>
    obtain ⟨e', he'⟩ := exists_iso_mutate_mutate s k hk
    refine ⟨(Quiver.Path.nil.cons (ClusterStep.mutate (s := s.mutate k hk) k hk :
      s.mutate k hk ⟶ (s.mutate k hk).mutate k hk)).cons
      (ClusterStep.iso e' : (s.mutate k hk).mutate k hk ⟶ s), ?_⟩
    exact Sanity.isTrivial_mutate_mutate_iso s k hk hk e' he'
  | iso e =>
    obtain ⟨e', he'⟩ := exists_iso_symm e
    refine ⟨Quiver.Path.nil.cons (ClusterStep.iso e' : t ⟶ s), fun K _ => ⟨fun x y h => ?_,
      fun a b h => ?_⟩⟩
    · simp only [Quiver.Path.comp_cons, Quiver.Path.comp_nil, ClusterTransformation.toriMap,
        Option.bind, ClusterStep.xMap, Option.some.injEq] at h
      subst h
      apply AddMonoidHom.toIntLinearMap_injective
      refine s.basis.ext fun i => ?_
      simp [he', Module.Basis.equiv_apply, Equiv.Perm.inv_def]
    · simp only [Quiver.Path.comp_cons, Quiver.Path.comp_nil, ClusterTransformation.toriMap,
        Option.bind, ClusterStep.aMap, Option.some.injEq] at h
      subst h
      apply AddMonoidHom.toIntLinearMap_injective
      refine s.quasidualBasis.ext fun i => ?_
      simp [he', Module.Basis.equiv_apply, Equiv.Perm.inv_def]

theorem exists_eq_class {s t : LatticeSeed I Λ}
    (f : (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ) ⟶ ⟨⟨t⟩⟩) :
    ∃ c : s.ClusterTransformation t,
      f = (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
        (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) := by
  have key : ∀ {u : Quiver.Symmetrify (LatticeSeed I Λ)}
      (p : @Quiver.Path (Quiver.Symmetrify (LatticeSeed I Λ)) _ s u),
      ∃ c : s.ClusterTransformation u,
        (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
          (Quot.mk _ p : (⟨s⟩ : Quiver.FreeGroupoid (LatticeSeed I Λ)) ⟶ ⟨u⟩) =
        (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
          (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) := by
    intro u p
    induction p with
    | nil => exact ⟨Quiver.Path.nil, rfl⟩
    | @cons b v p e ih =>
      obtain ⟨c, hc⟩ := ih
      have hsplit := (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map_comp
        (Quot.mk _ p : (⟨s⟩ : Quiver.FreeGroupoid (LatticeSeed I Λ)) ⟶ ⟨b⟩)
        (Quot.mk _ e.toPath : (⟨b⟩ : Quiver.FreeGroupoid (LatticeSeed I Λ)) ⟶ ⟨v⟩)
      rcases e with e | e
      · refine ⟨c.cons e, ?_⟩
        refine hsplit.trans ?_
        rw [hc]
        refine Eq.trans ?_ (class_comp c (Quiver.Path.nil.cons e)).symm
        congr 1
      · obtain ⟨r, hr⟩ := exists_step_inverse e
        refine ⟨c.comp r, ?_⟩
        refine hsplit.trans ?_
        rw [hc]
        refine Eq.trans ?_ (class_comp c r).symm
        congr 1
        have hloop := (CategoryTheory.Quotient.sound _ (TrivialHomRel.of _ hr)).trans
          (CategoryTheory.Functor.map_id _ _)
        have h3 := (congrArg (· ≫ _) (class_single (s := v) (t := b) e).symm).trans
          ((class_comp (Quiver.Path.nil.cons e) r).symm.trans hloop)
        have hinv : ((Quot.mk _ (Quiver.Hom.toPath (Sum.inr e : b ⟶ v)) :
            (⟨b⟩ : Quiver.FreeGroupoid (LatticeSeed I Λ)) ⟶ ⟨v⟩) ≫
            (Quiver.FreeGroupoid.of _).map e) = 𝟙 _ :=
          Groupoid.inv_comp ((Quiver.FreeGroupoid.of _).map e)
        have h2 :=
          ((CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map_comp
            _ _).symm.trans
          ((congrArg (CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map
            hinv).trans
            ((CategoryTheory.Quotient.functor (TrivialHomRel (I := I) (Λ := Λ))).map_id _))
        exact (Category.comp_id _).symm.trans ((congrArg (fun z => _ ≫ z) h3.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) h2).trans
            (Category.id_comp _))))
  induction f using Quot.ind with
  | mk g =>
    induction g using Quot.ind with
    | mk p => exact key p

theorem nonempty_mulEquiv_component_aut (s : LatticeSeed I Λ) :
    Nonempty (Aut (⟨⟨⟨s⟩⟩, rfl⟩ : ClusterModularGroupoid.Component s) ≃* s.ClusterModularGroup) :=
  ⟨(ObjectProperty.fullyFaithfulι _).autMulEquivOfFullyFaithful _⟩

end ClusterEnsemble.LatticeSeed.ModularGroupFurtherChecks2
