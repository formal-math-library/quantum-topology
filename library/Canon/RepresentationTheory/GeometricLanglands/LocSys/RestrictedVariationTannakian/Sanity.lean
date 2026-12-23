import Canon.RepresentationTheory.GeometricLanglands.LocSys.RestrictedVariationTannakian

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory Triangulated

noncomputable section

namespace CategoryTheory.LaxBraidedFunctor

/-- `𝟭 ⋙ σ ≅ σ` as lax braided functors. -/
def idCompIso {A D : Type*} [Category A] [Category D] [MonoidalCategory A] [BraidedCategory A]
    [MonoidalCategory D] [BraidedCategory D] (σ : LaxBraidedFunctor A D) :
    LaxBraidedFunctor.of (𝟭 A ⋙ σ.toFunctor) ≅ σ :=
  isoOfComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((congrArg (Functor.LaxMonoidal.ε σ.toFunctor ≫ ·)
      (σ.map_id _)).trans (Category.comp_id _)))
    (fun X Y => (Category.comp_id _).trans <|
      ((congrArg (Functor.LaxMonoidal.μ σ.toFunctor X Y ≫ ·) (σ.map_id _)).trans
        (Category.comp_id _)).trans <|
      (Category.id_comp _).symm.trans (congrArg (· ≫ Functor.LaxMonoidal.μ σ.toFunctor X Y)
        (MonoidalCategory.id_tensorHom_id _ _).symm))

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [MonoidalCategory B]
  [SymmetricCategory B] (tB : TStructure B)

/-- The identity of `B` is a point of `Maps(B, B)` (the tautological point of `Maps(Rep(G), H)`
for `H = Rep(G)`): strong, exact, right t-exact with no shift, and continuous. -/
theorem isRightTExactBraided_id : IsRightTExactBraided tB tB (LaxBraidedFunctor.of (𝟭 B)) :=
  ⟨inferInstanceAs (IsIso (𝟙 _)), fun _ _ => inferInstanceAs (IsIso (𝟙 _)),
    ⟨inferInstanceAs ((𝟭 B).CommShift ℤ), inferInstanceAs (𝟭 B).IsTriangulated⟩, fun _ _ h => h,
    fun J => inferInstanceAs (PreservesColimitsOfShape (Discrete J) (𝟭 B))⟩

/-- Points are additive functors: exactness is part of the definition. -/
theorem additive_of_isRightTExactBraided (F : LaxBraidedFunctor B B)
    (hF : IsRightTExactBraided tB tB F) : F.toFunctor.Additive := by
  obtain ⟨-, -, ⟨_, _⟩, -, -⟩ := hF
  infer_instance

/-- Points preserve coproducts (of every size `v₁` family): continuity is part of the
definition (AGKRRV footnote 11, §0.9.4). -/
theorem preservesColimitsOfShape_discrete_of_isRightTExactBraided (F : LaxBraidedFunctor B B)
    (hF : IsRightTExactBraided tB tB F) (J : Type v₁) :
    PreservesColimitsOfShape (Discrete J) F.toFunctor :=
  hF.2.2.2.2 J

/-- For `P = M` (`q^P` is precomposition with `𝟭`) every point lies in its own fibre. -/
theorem isInParabolicFiber_id (σ : LaxBraidedFunctor B B) (hσ : IsRightTExactBraided tB tB σ) :
    IsInParabolicFiber (𝟭 B) tB tB σ σ :=
  ⟨hσ, ⟨idCompIso σ⟩⟩

/-- The fibre over a `σ_M` that is not symmetric monoidal (`ε` not invertible) is empty: its
points `τ` are strong and `i` is monoidal, so `i ⋙ τ ≅ σ_M` would make `ε` of `σ_M`
invertible. -/
theorem not_isInParabolicFiber_of_not_isIso_ε {A : Type u₂} [Category.{v₂} A]
    [MonoidalCategory A] [BraidedCategory A] (i : A ⥤ B) [i.Braided]
    (σ : LaxBraidedFunctor A B) (hσ : ¬ IsIso (Functor.LaxMonoidal.ε σ.toFunctor))
    (τ : LaxBraidedFunctor B B) : ¬ IsInParabolicFiber i tB tB σ τ := by
  rintro ⟨⟨hε, -⟩, ⟨e⟩⟩
  apply hσ
  have h1 : IsIso (Functor.LaxMonoidal.ε (i ⋙ τ.toFunctor)) := by
    rw [Functor.LaxMonoidal.comp_ε]
    infer_instance
  have h2 : IsIso (e.hom.hom.hom.app (𝟙_ A)) :=
    ⟨e.inv.hom.hom.app (𝟙_ A), congrArg (fun φ => φ.hom.hom.app (𝟙_ A)) e.hom_inv_id,
      congrArg (fun φ => φ.hom.hom.app (𝟙_ A)) e.inv_hom_id⟩
  have h3 : Functor.LaxMonoidal.ε (i ⋙ τ.toFunctor) ≫ e.hom.hom.hom.app (𝟙_ A) =
      Functor.LaxMonoidal.ε σ.toFunctor :=
    NatTrans.IsMonoidal.unit (τ := e.hom.hom.hom)
  rw [← h3]
  exact IsIso.comp_isIso' h1 h2

/-- With no proper parabolic (a torus), every point is irreducible. -/
theorem isIrreduciblePoint_of_isEmpty (σ : LaxBraidedFunctor B B) :
    IsIrreduciblePoint (ι := PEmpty) (P := fun _ => B) (fun _ => 𝟭 B) (fun _ => tB) tB σ :=
  fun i => i.elim

/-- If `P = G` is (wrongly) listed as a proper parabolic, no point is irreducible. -/
theorem not_isIrreduciblePoint_of_id (σ : LaxBraidedFunctor B B)
    (hσ : IsRightTExactBraided tB tB σ) :
    ¬ IsIrreduciblePoint (ι := PUnit) (P := fun _ => B) (fun _ => 𝟭 B) (fun _ => tB) tB σ :=
  fun h => h PUnit.unit σ (isInParabolicFiber_id tB σ hσ)

end CategoryTheory.LaxBraidedFunctor

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (A : CommAlgCat.{u} k)

/-- The trivial group functor `1`. -/
abbrev trivialGroupFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit)

/-- `MapsGrp(1, G)(A)` has at most one point. -/
theorem mapsGrp_trivial_subsingleton : Subsingleton ((mapsGrp trivialGroupFunctor G).obj A) :=
  ⟨fun φ ψ => NatTrans.ext <| funext fun X => GrpCat.hom_ext <| MonoidHom.ext fun _ =>
    (map_one (φ.app X).hom).trans (map_one (ψ.app X).hom).symm⟩

/-- `MapsGrp(1, G)(A)` contains the trivial homomorphism. -/
theorem mapsGrp_trivial_nonempty : Nonempty ((mapsGrp trivialGroupFunctor G).obj A) :=
  ⟨{ app := fun _ => GrpCat.ofHom 1
     naturality := fun _ _ f => GrpCat.hom_ext <| MonoidHom.ext fun _ =>
       (map_one (G.map f.right).hom).symm }⟩

/-- `MapsGrp(1, G)(A)` has exactly one point. -/
theorem card_mapsGrp_trivial : Nat.card ((mapsGrp trivialGroupFunctor G).obj A) = 1 := by
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨mapsGrp_trivial_subsingleton G A, mapsGrp_trivial_nonempty G A⟩

end AlgebraicGeometry.AffineGroupScheme

namespace CategoryTheory.Functor

variable {e : Type u} [Field e] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (ω : C ⥤ ModuleCat.{u} e) [ω.Monoidal]

/-- The trivial `Fil_ℤ`-lift (`P = G`): every `ω(X)` in degrees `≥ 0`. -/
def trivialFilteredLift : ω.FilteredLift ℤ where
  fil _ r := if 0 ≤ r then ⊤ else ⊥
  monotone_fil X a b hab := by
    show (if 0 ≤ a then (⊤ : Submodule e (ω.obj X)) else ⊥) ≤ if 0 ≤ b then ⊤ else ⊥
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact le_top |
      exact absurd (h₁.trans hab) h₂
  exists_fil_eq_top _ := ⟨0, if_pos le_rfl⟩
  exists_fil_eq_bot _ := ⟨-1, if_neg (by omega)⟩
  fil_eventually_const _ r := ⟨r + 1, by omega, fun t h₁ h₂ => by rw [show t = r by omega]⟩
  map_fil_le _ r := by
    split_ifs
    · exact le_top
    · rw [Submodule.map_bot]
  fil_unit _ := rfl
  fil_tensor X Y r := by
    split_ifs with hr
    · refine (top_unique (le_trans ?_ (le_iSup _ 0))).symm
      simp only [le_refl, ↓reduceIte, sub_zero, hr]
      rintro x -
      exact Submodule.mem_map.mpr ⟨(OplaxMonoidal.δ ω X Y).hom x,
        Submodule.eq_top_iff'.mp (TensorProduct.map₂_mk_top_top_eq_top e (ω.obj X) (ω.obj Y)) _,
        congrArg (fun f => f.hom x) (Monoidal.δ_μ ω X Y)⟩
    · refine (iSup_eq_bot.mpr fun a => ?_).symm
      by_cases ha : 0 ≤ a
      · rw [if_neg (show ¬ (0 : ℤ) ≤ r - a by omega), Submodule.map₂_bot_right, Submodule.map_bot]
      · rw [if_neg ha, Submodule.map₂_bot_left, Submodule.map_bot]

/-- The trivial filtration is a `Fil_ℤ`-lift of every symmetric monoidal `ω`. -/
theorem exists_trivial_filteredLift :
    ∃ L : ω.FilteredLift ℤ, ∀ X r, L.fil X r = if 0 ≤ r then ⊤ else ⊥ :=
  ⟨trivialFilteredLift ω, fun _ _ => rfl⟩

/-- The trivial filtration shifted by one is not a lift: `Fil(1)` must start in degree `0`. -/
theorem not_exists_filteredLift_shift :
    ¬ ∃ L : ω.FilteredLift ℤ, ∀ X r, L.fil X r = if 1 ≤ r then ⊤ else ⊥ := by
  rintro ⟨L, hL⟩
  have h := L.fil_unit 0
  rw [hL, if_neg (show ¬ (1 : ℤ) ≤ 0 by omega), if_pos le_rfl] at h
  have hx : ∀ x : ω.obj (𝟙_ C), x = 0 := fun x =>
    (Submodule.mem_bot e).mp (h ▸ Submodule.mem_top)
  have h1 : (OplaxMonoidal.η ω).hom ((LaxMonoidal.ε ω).hom (1 : e)) = (1 : e) :=
    congrArg (fun f => f.hom (1 : e)) (Monoidal.ε_η ω)
  rw [hx ((LaxMonoidal.ε ω).hom (1 : e)), map_zero] at h1
  exact one_ne_zero (α := e) h1.symm

/-- The trivial lift of the identity of `Vect_ℚ`. -/
def trivialFilteredLiftRat : (𝟭 (ModuleCat.{0} ℚ)).FilteredLift ℤ :=
  trivialFilteredLift _

/-- The fibre functor on the characters `χ_n` of `G_m` (`Discrete ℤ`, tensor product
`χ_n ⊗ χ_m = χ_{n+m}`): every `χ_n` goes to the line `ℚ`. -/
abbrev charFibre : Discrete ℤ ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (𝟙_ (ModuleCat.{0} ℚ))

/-- `charFibre` is monoidal, `ℚ ⊗ ℚ ≅ ℚ`. -/
instance charFibreMonoidal : charFibre.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{0} ℚ))
      associativity := fun _ _ _ => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        monoidal_coherence
      left_unitality := fun _ => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          Iso.refl_hom, id_whiskerRight, Category.id_comp]
      right_unitality := fun _ => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, unitors_equal] }

/-- The weight filtration of the `G_m`-characters for the cocharacter `λ = id` (`P = G = G_m`,
`λ` dominant and regular): `Fil(χ_n)_r = ω(χ_n)` if `⟨χ_n, λ⟩ = n ≤ r`, else `0`. A
non-trivial `Fil_ℤ`-lift of the fibre functor `charFibre`, with a non-zero graded piece in
every degree. Catalogue: rt-con-parabolic-reductions-g-torsor-correspond-filtered-lifts-fibe. -/
def weightFilteredLiftRat : charFibre.FilteredLift ℤ where
  fil X r := if X.as ≤ r then ⊤ else ⊥
  monotone_fil X a b hab := by
    show (if X.as ≤ a then (⊤ : Submodule ℚ _) else ⊥) ≤ if X.as ≤ b then ⊤ else ⊥
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact le_top |
      exact absurd (h₁.trans hab) h₂
  exists_fil_eq_top X := ⟨X.as, if_pos le_rfl⟩
  exists_fil_eq_bot X := ⟨X.as - 1, if_neg (by omega)⟩
  fil_eventually_const _ r := ⟨r + 1, by omega, fun t h₁ h₂ => by rw [show t = r by omega]⟩
  map_fil_le {X Y} f r := by
    show Submodule.map _ (if X.as ≤ r then ⊤ else ⊥) ≤ if Y.as ≤ r then ⊤ else ⊥
    rw [Discrete.eq_of_hom f]
    split_ifs
    · exact le_top
    · rw [Submodule.map_bot]
  fil_unit _ := rfl
  fil_tensor X Y r := by
    show (if X.as + Y.as ≤ r then ⊤ else ⊥) = _
    split_ifs with hr
    · refine (top_unique (le_trans ?_ (le_iSup _ X.as))).symm
      simp only [le_refl, ↓reduceIte, show Y.as ≤ r - X.as by omega]
      rintro x -
      exact Submodule.mem_map.mpr ⟨(OplaxMonoidal.δ charFibre X Y).hom x,
        Submodule.eq_top_iff'.mp (TensorProduct.map₂_mk_top_top_eq_top ℚ _ _) _,
        congrArg (fun f => f.hom x) (Monoidal.δ_μ charFibre X Y)⟩
    · refine (iSup_eq_bot.mpr fun a => ?_).symm
      by_cases ha : X.as ≤ a
      · rw [if_neg (show ¬ Y.as ≤ r - a by omega), Submodule.map₂_bot_right,
          Submodule.map_bot]
      · rw [if_neg ha, Submodule.map₂_bot_left, Submodule.map_bot]

/-- The weight lift is not the trivial one: `Fil(χ_1)_0 = 0 ≠ ω(χ_1)`, and `ω(χ_{-1})` sits in
degree `-1`. -/
theorem weightFilteredLiftRat_fil :
    weightFilteredLiftRat.fil ⟨1⟩ 0 = ⊥ ∧ weightFilteredLiftRat.fil ⟨-1⟩ (-1) = ⊤ ∧
      weightFilteredLiftRat.fil ⟨0⟩ (-1) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [weightFilteredLiftRat]

/-- `gr_1 ω(χ_1) ≠ 0`: `Fil(χ_1)_0` is a proper subspace. -/
theorem weightFilteredLiftRat_fil_ne_top : weightFilteredLiftRat.fil ⟨1⟩ 0 ≠ ⊤ := by
  rw [weightFilteredLiftRat_fil.1]
  show (⊥ : Submodule ℚ ℚ) ≠ ⊤
  exact bot_ne_top

end CategoryTheory.Functor

namespace MulAction

/-- `Perm(Fin 2)` acts on `Fin 2` with one orbit. -/
instance uniqueOrbitPermFinTwo : Unique (orbitRel.Quotient (Equiv.Perm (Fin 2)) (Fin 2)) where
  default := Quot.mk _ (0 : Fin 2)
  uniq q := by
    induction q using Quot.ind with
    | mk x => exact Quot.sound (show x ∈ orbit (Equiv.Perm (Fin 2)) (0 : Fin 2) from
        mem_orbit_iff.mpr ⟨Equiv.swap 0 x, by rw [Equiv.Perm.smul_def, Equiv.swap_apply_left]⟩)

/-- `Perm(Fin 2)` acts trivially on a point, with one orbit. -/
instance uniqueOrbitPermFinTwoPUnit :
    Unique (orbitRel.Quotient (Equiv.Perm (Fin 2)) PUnit.{1}) where
  default := Quot.mk _ PUnit.unit
  uniq q := by
    induction q using Quot.ind with
    | mk x => rfl

/-- `Perm(Fin 2)` acts freely on `Fin 2`. -/
theorem stabilizer_permFinTwo (x : Fin 2) : stabilizer (Equiv.Perm (Fin 2)) x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  rw [mem_stabilizer_iff, Equiv.Perm.smul_def] at hg
  revert g x
  decide

/-- The stabiliser of the point under the trivial action is the whole group. -/
theorem stabilizer_permFinTwo_pUnit (x : PUnit.{1}) :
    stabilizer (Equiv.Perm (Fin 2)) x = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun _ => Subsingleton.elim _ _

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] (coh : Subgroup Γ → ℕ → Type w)
  [∀ K n, AddCommGroup (coh K n)] (n : ℕ)

/-- No points, no orbits: the derived invariants of an empty `X` vanish. -/
theorem subsingleton_derivedOrbitInvariants_of_isEmpty [IsEmpty X] :
    Subsingleton (derivedOrbitInvariants Γ X coh n) := by
  have : IsEmpty (orbitRel.Quotient Γ X) := ⟨fun o => Quotient.inductionOn' o isEmptyElim⟩
  exact ⟨fun a b => DFinsupp.ext fun o => isEmptyElim o⟩

/-- If every stabiliser is `K`, every orbit contributes `coh K`. -/
theorem derivedOrbitInvariants_of_stabilizer_eq (K : Subgroup Γ)
    (h : ∀ x : X, stabilizer Γ x = K) :
    derivedOrbitInvariants Γ X coh n = DirectSum (orbitRel.Quotient Γ X) fun _ => coh K n := by
  have key : ∀ s t : orbitRel.Quotient Γ X → Subgroup Γ, s = t →
      (DirectSum (orbitRel.Quotient Γ X) fun o => coh (s o) n) =
        DirectSum (orbitRel.Quotient Γ X) fun o => coh (t o) n := by
    rintro s t rfl
    rfl
  exact key (fun o => stabilizer Γ o.out) (fun _ => K) (funext fun o => h o.out)

/-- A free action: every orbit contributes `coh ⊥` (the cohomology of the trivial group, the
one copy of `k` of the naive invariants), so the derived invariants are `⊕_{orbits} coh ⊥`. -/
theorem derivedOrbitInvariants_of_free (h : ∀ x : X, stabilizer Γ x = ⊥) :
    derivedOrbitInvariants Γ X coh n = DirectSum (orbitRel.Quotient Γ X) fun _ => coh ⊥ n :=
  derivedOrbitInvariants_of_stabilizer_eq coh n ⊥ h

/-- One free orbit, one summand: with `coh K = ℤ/(|K| + 2)`, the derived invariants of
`Perm(Fin 2)` on `Fin 2` (free, transitive) have `3` elements (not `9`, as one summand per
point would give, and not `4`, as the whole group's `coh` would). -/
theorem card_derivedOrbitInvariants_permFinTwo :
    Nat.card (derivedOrbitInvariants (Equiv.Perm (Fin 2)) (Fin 2)
      (fun K _ => ZMod (Nat.card K + 2)) 0) = 3 := by
  rw [derivedOrbitInvariants_of_free _ _ stabilizer_permFinTwo, Subgroup.card_bot]
  exact (Nat.card_congr (DirectSum.id (ZMod 3)
    (orbitRel.Quotient (Equiv.Perm (Fin 2)) (Fin 2))).toEquiv).trans (Nat.card_zmod 3)

/-- The summand depends on the stabiliser: under the trivial action of `Perm(Fin 2)` on a
point, with `coh K = ℤ/(|K| + 2)`, the derived invariants have `4` elements (the stabiliser is
the whole group of order `2`), not `3` (the naive, trivial-stabiliser answer). -/
theorem card_derivedOrbitInvariants_trivialAction :
    Nat.card (derivedOrbitInvariants (Equiv.Perm (Fin 2)) PUnit.{1}
      (fun K _ => ZMod (Nat.card K + 2)) 0) = 4 := by
  have h4 : Nat.card (Equiv.Perm (Fin 2)) + 2 = 4 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [derivedOrbitInvariants_of_stabilizer_eq _ _ ⊤ stabilizer_permFinTwo_pUnit,
    Subgroup.card_top, h4]
  exact (Nat.card_congr (DirectSum.id (ZMod 4)
    (orbitRel.Quotient (Equiv.Perm (Fin 2)) PUnit.{1})).toEquiv).trans (Nat.card_zmod 4)

end MulAction

namespace AlgebraicGeometry.AffineGrassmannian

/-- A coproduct over `α ⊕ β` is the binary coproduct of the coproducts over `α` and `β`. -/
def sigmaSumIso {C : Type u₁} [Category.{v₁} C] {α β : Type} [Finite α] [Finite β]
    [HasFiniteCoproducts C] (g : α ⊕ β → C) :
    (∐ fun j => g (Sum.inl j)) ⨿ (∐ fun j => g (Sum.inr j)) ≅ ∐ g where
  hom := coprod.desc (Sigma.desc fun j => Sigma.ι g (Sum.inl j))
    (Sigma.desc fun j => Sigma.ι g (Sum.inr j))
  inv := Sigma.desc fun x => match x with
    | Sum.inl j => Sigma.ι (fun j => g (Sum.inl j)) j ≫ coprod.inl
    | Sum.inr j => Sigma.ι (fun j => g (Sum.inr j)) j ≫ coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext <;> apply Sigma.hom_ext <;> intro j
    · rw [coprod.inl_desc_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
    · rw [coprod.inr_desc_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
  inv_hom_id := by
    apply Sigma.hom_ext
    rintro (j | j)
    · rw [Sigma.ι_desc_assoc, Category.comp_id, Category.assoc, coprod.inl_desc, Sigma.ι_desc]
    · rw [Sigma.ι_desc_assoc, Category.comp_id, Category.assoc, coprod.inr_desc, Sigma.ι_desc]

open HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N] (F : ShriekSheafFormalism.{w} (Type u))
  [HasFiniteCoproducts (F.D (AffineGrassmannian k H k))]
  (perv : ObjectProperty (F.D (AffineGrassmannian k H k))) (G : SplitReductiveGroup k H ι M N)
  (b : G.rootDatum.Base)
  (tate : ℤ → F.D (AffineGrassmannian k H k) ⥤ F.D (AffineGrassmannian k H k))

/-- An object of `Sat_G` isomorphic to one Tate twist `IC_μ(i)`, `μ` dominant and `IC_μ`
normalised by `IC_μ|_{Gr_μ} = ℚ_ℓ[⟨2ρ, μ⟩]`, lies in `Sat_G^T`. -/
theorem isSatakeTate_of_twist (μ : N) (hμ : μ ∈ b.dominantCoweights) (i : ℤ)
    (ic : F.IntersectionComplex perv (orbitClosure G b μ) (coweightOrbit G μ)
      (G.rootDatum.toLinearMap b.twoRho μ))
    (A : FinitelySupportedSpherical F perv G) (e : A.obj ≅ (tate i).obj ic.obj) :
    IsSatakeTate F perv G b tate A :=
  ⟨1, fun _ => μ, fun _ => hμ, fun _ => i, fun _ => ic,
    ⟨e ≪≫ (coproductUniqueIso fun _ : Fin 1 => (tate i).obj ic.obj).symm⟩⟩

/-- `Sat_G^T` is closed under isomorphism in `Sat_G`. -/
theorem isSatakeTate_of_iso {A A' : FinitelySupportedSpherical F perv G} (e : A' ≅ A)
    (h : IsSatakeTate F perv G b tate A) : IsSatakeTate F perv G b tate A' := by
  obtain ⟨n, μ, hμ, i, ic, ⟨e'⟩⟩ := h
  exact ⟨n, μ, hμ, i, ic, ⟨(ObjectProperty.ι _).mapIso e ≪≫ e'⟩⟩

/-- The empty direct sum: an object of `Sat_G` that is initial in `D(Gr)` lies in `Sat_G^T`. -/
theorem isSatakeTate_of_isInitial (A : FinitelySupportedSpherical F perv G)
    (hA : IsInitial A.obj) : IsSatakeTate F perv G b tate A :=
  ⟨0, Fin.elim0, fun j => j.elim0, Fin.elim0, fun j => j.elim0,
    ⟨{ hom := hA.to _
       inv := Sigma.desc fun j => j.elim0
       hom_inv_id := hA.hom_ext _ _
       inv_hom_id := Sigma.hom_ext _ _ fun j => j.elim0 }⟩⟩

/-- `Sat_G^T` is closed under binary direct sums: if `A`, `A'` lie in it and `A'' ≅ A ⨿ A'`
in `D(Gr)`, then `A''` lies in it (the two finite sums are concatenated). -/
theorem isSatakeTate_of_coprod {A A' A'' : FinitelySupportedSpherical F perv G}
    (h : IsSatakeTate F perv G b tate A) (h' : IsSatakeTate F perv G b tate A')
    (e : A''.obj ≅ A.obj ⨿ A'.obj) : IsSatakeTate F perv G b tate A'' := by
  obtain ⟨n, μ, hμ, i, ic, ⟨f⟩⟩ := h
  obtain ⟨n', μ', hμ', i', ic', ⟨f'⟩⟩ := h'
  let ν : Fin n ⊕ Fin n' → N := Sum.elim μ μ'
  let ics : ∀ x, F.IntersectionComplex perv (orbitClosure G b (ν x)) (coweightOrbit G (ν x))
      (G.rootDatum.toLinearMap b.twoRho (ν x)) := fun x => Sum.rec ic ic' x
  let g : Fin n ⊕ Fin n' → F.D (AffineGrassmannian k H k) := fun x =>
    (tate (Sum.elim i i' x)).obj (ics x).obj
  have hν : ∀ x, ν x ∈ b.dominantCoweights := fun x => match x with
    | Sum.inl j => hμ j
    | Sum.inr j => hμ' j
  exact ⟨n + n', ν ∘ finSumFinEquiv.symm, fun j => hν _, Sum.elim i i' ∘ finSumFinEquiv.symm,
    fun j => ics (finSumFinEquiv.symm j),
    ⟨e ≪≫ coprod.mapIso f f' ≪≫ sigmaSumIso g ≪≫ (Sigma.reindex finSumFinEquiv.symm g).symm⟩⟩

end AlgebraicGeometry.AffineGrassmannian

