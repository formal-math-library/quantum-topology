import Canon.RepresentationTheory.Endoscopy.StableConjugacy
import Canon.RepresentationTheory.Endoscopy.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.MeasureTheory.Measure.Count

universe u

open CategoryTheory MonoidalCategory MeasureTheory

noncomputable section

namespace AlgebraicGroup.StableConjugacySanity

section Stable

variable {F : Type u} [Field F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) {c : CommAlgCat.{u} F ⥤ Type u}

/-- `G(F) → G(F[ε] ⊗ F)` along `F → F[ε]`, through which `G(F)` acts on `𝔤(F)` by
conjugation (as in `lieCentralizer`). -/
abbrev adIncl : G.obj (CommAlgCat.of F F) →* G.obj (CommAlgCat.of F (DualNumber F) ⊗
    CommAlgCat.of F F) :=
  (G.map ((λ_ (CommAlgCat.of F F)).inv ≫
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom F F F) ▷ CommAlgCat.of F F))).hom

/-- Degenerate case: when `c(F)` is a point there is one stable class, all of `𝔤(F)` (fails if
the class drops points of the fibre, e.g. `γ = 1`, i.e. `0 ∈ 𝔤(F)`).
Catalogue: nt-def-stable-conjugacy-class. -/
theorem stableClass_eq_univ_of_subsingleton [Subsingleton (c.obj (CommAlgCat.of F F))]
    (χ : lieAlgebraFunctor G ⋙ forget GrpCat ⟶ c) (a : c.obj (CommAlgCat.of F F)) :
    stableClass G χ a = Set.univ :=
  Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _

/-- A stable class is stable under the adjoint action of `G(F)` when `χ` is `Ad`-invariant
(characterisation 2; `Ad g` is conjugation by the image of `g` in `G(F[ε] ⊗ F)`).
Catalogue: nt-def-stable-conjugacy-class. -/
theorem stableClass_ad_stable (χ : lieAlgebraFunctor G ⋙ forget GrpCat ⟶ c)
    (hχ : ∀ (g : G.obj (CommAlgCat.of F F)) (γ γ' : lieAlgebraPoints G (CommAlgCat.of F F)),
      γ'.1 = adIncl G g * γ.1 * (adIncl G g)⁻¹ → χ.app _ γ' = χ.app _ γ)
    (a : c.obj (CommAlgCat.of F F)) (g : G.obj (CommAlgCat.of F F))
    {γ γ' : lieAlgebraPoints G (CommAlgCat.of F F)}
    (h : γ'.1 = adIncl G g * γ.1 * (adIncl G g)⁻¹) (hγ : γ ∈ stableClass G χ a) :
    γ' ∈ stableClass G χ a :=
  (hχ g γ γ' h).trans hγ

/-- Distinct stable classes have disjoint sets of `F`-points.
Catalogue: nt-def-stable-conjugacy-class. -/
theorem stableClass_disjoint (χ : lieAlgebraFunctor G ⋙ forget GrpCat ⟶ c)
    {a b : c.obj (CommAlgCat.of F F)} (h : a ≠ b) :
    Disjoint (stableClass G χ a) (stableClass G χ b) :=
  Set.disjoint_left.2 fun γ (ha : χ.app (CommAlgCat.of F F) γ = a)
    (hb : χ.app (CommAlgCat.of F F) γ = b) => h (ha.symm.trans hb)

/-- Every `γ ∈ 𝔤(F)` lies in the stable class of its characteristic polynomial `χ(γ)`.
Catalogue: nt-def-stable-conjugacy-class. -/
theorem mem_stableClass_self (χ : lieAlgebraFunctor G ⋙ forget GrpCat ⟶ c)
    (γ : lieAlgebraPoints G (CommAlgCat.of F F)) :
    γ ∈ stableClass G χ (χ.app (CommAlgCat.of F F) γ) := rfl

end Stable

section Torus

variable {C : Type u} [CommRing C] (A : Type u) [CommRing A] [Algebra C A] {W : Type*} [Group W]
  (T : CommAlgCat.{u} C ⥤ GrpCat.{u}) (ρ : W →* (A ≃ₐ[C] A)) (act : W →* Aut T)

/-- Agreement: `J_a(R')` is Ngô's `J¹` at `R'` viewed as a `C`-algebra through `a` (fails for the
Weil restriction `Res_{t/c}(T × t)`, which forgets `W`-equivariance).
Catalogue: nt-con-the-torus-j-a-attached-to-a-regular-semisimple-characteristi. -/
theorem torusJ_obj (R : Type u) [CommRing R] [Algebra C R] (R' : CommAlgCat.{u} R) :
    (torusJ A T ρ act R).obj R' =
      (jOne A T ρ act).obj ((CommAlgCat.restrictScalarsAlgebraMap C R).obj R') := rfl

/-- Degenerate case: for `W = 1` every map `Spec(A ⊗_C R') → T` is a point of `J_a`.
Catalogue: nt-con-the-torus-j-a-attached-to-a-regular-semisimple-characteristi. -/
theorem torusJ_surjective_of_subsingleton [Subsingleton W] (R : Type u) [CommRing R]
    [Algebra C R] (R' : CommAlgCat.{u} R) :
    Function.Surjective fun x : (torusJ A T ρ act R).obj R' =>
      Subtype.val (p := (· ∈ jOnePoints A T ρ act
        ((CommAlgCat.restrictScalarsAlgebraMap C R).obj R'))) x :=
  fun g => ⟨(⟨g, Subgroup.mem_iInf.mpr fun w => by
    obtain rfl := Subsingleton.elim w 1
    have h1 : CommAlgCat.ofHom (ρ 1).toAlgHom = 𝟙 (CommAlgCat.of C A) :=
      (congrArg (fun e : A ≃ₐ[C] A => CommAlgCat.ofHom e.toAlgHom) (map_one ρ)).trans rfl
    show (T.map (CommAlgCat.ofHom (ρ 1).toAlgHom ▷
        ((CommAlgCat.restrictScalarsAlgebraMap C R).obj R')) ≫
      (act 1).hom.app _).hom g = g
    rw [h1, id_whiskerRight, CategoryTheory.Functor.map_id, Category.id_comp, map_one]
    rfl⟩ : jOnePoints A T ρ act ((CommAlgCat.restrictScalarsAlgebraMap C R).obj R')), rfl⟩

/-- With `W` acting trivially on `T`, the image of `T(R') → T(A ⊗_C R')` (along `R' → A ⊗_C R'`)
lies in `J_a(R')`: constant maps are `W`-equivariant, as each `ρ w` is a `C`-algebra map (fails
for a fixed-point condition twisting by anything but `ρ w ⊗ 1`).
Catalogue: nt-con-the-torus-j-a-attached-to-a-regular-semisimple-characteristi. -/
theorem torusJ_map_of_act_eq_one (hact : act = 1) (R : Type u) [CommRing R] [Algebra C R]
    (R' : CommAlgCat.{u} R) (x : T.obj ((CommAlgCat.restrictScalarsAlgebraMap C R).obj R')) :
    ∃ y : (torusJ A T ρ act R).obj R',
      Subtype.val (p := (· ∈ jOnePoints A T ρ act
        ((CommAlgCat.restrictScalarsAlgebraMap C R).obj R'))) y =
      (T.map ((λ_ _).inv ≫ (CommAlgCat.ofHom (Algebra.ofId C A) ▷
        (CommAlgCat.restrictScalarsAlgebraMap C R).obj R'))).hom x := by
  subst hact
  refine ⟨⟨_, Subgroup.mem_iInf.mpr fun w => ?_⟩, rfl⟩
  have h1 : CommAlgCat.ofHom (Algebra.ofId C A) ≫ CommAlgCat.ofHom (ρ w).toAlgHom =
      CommAlgCat.ofHom (Algebra.ofId C A) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hid : ∀ Y, (1 : Aut T).hom.app Y = 𝟙 _ := fun _ => rfl
  show (T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ _) ≫ ((1 : W →* Aut T) w).hom.app _).hom
    ((T.map ((λ_ _).inv ≫ (CommAlgCat.ofHom (Algebra.ofId C A) ▷ _))).hom x) = MonoidHom.id _ _
  rw [MonoidHom.one_apply, hid, Category.comp_id, ← MonoidHom.comp_apply, ← GrpCat.hom_comp,
    ← T.map_comp, Category.assoc, ← comp_whiskerRight, h1]
  rfl

end Torus

section Pointed

variable {F : Type u} [Field F] {W O : Type*} [Group W] [Group O] {φ : O →* MulAut W}

/-- Degenerate case (`S = Spec F` split by `E = F`): `Gal(F/F) = 1`, so every point of `T(F ⊗ R)`
is a point of the pointed `J_a`, whatever `π_a^•`.
Catalogue: nt-con-pointed-galois-theoretic-description-of-the-torus-j-a. -/
theorem pointedTorusJ_self_surjective (T : CommAlgCat.{u} F ⥤ GrpCat.{u})
    (πa : (F ≃ₐ[F] F) →* W ⋊[φ] O) (actT : W ⋊[φ] O →* Aut T) (R : CommAlgCat.{u} F) :
    Function.Surjective fun x : (pointedTorusJ F T πa actT).obj R =>
      Subtype.val (p := (· ∈ galoisTwistFormPoints F πa actT R)) x :=
  fun g => ⟨(⟨g, Subgroup.mem_iInf.mpr fun σ => by
    obtain rfl : σ = 1 := AlgEquiv.ext fun x => σ.commutes x
    have h1 : CommAlgCat.ofHom (1 : F ≃ₐ[F] F).toAlgHom = 𝟙 (CommAlgCat.of F F) := rfl
    show (T.map (CommAlgCat.ofHom (1 : F ≃ₐ[F] F).toAlgHom ▷ R) ≫
      (actT (πa 1)).hom.app _).hom g = g
    rw [h1, id_whiskerRight, CategoryTheory.Functor.map_id, Category.id_comp, map_one, map_one]
    rfl⟩ : galoisTwistFormPoints F πa actT R), rfl⟩

/-- If `actT ∘ π_a^•` is trivial, the image of `T(R) → T(E ⊗_F R)` (along `R → E ⊗_F R`) lies in
the pointed `J_a(R)`: every `σ ∈ Aut_F(E)` fixes `F` (fails for a twist by anything but `σ ⊗ 1`).
Catalogue: nt-con-pointed-galois-theoretic-description-of-the-torus-j-a. -/
theorem pointedTorusJ_map_of_trivial (E : Type u) [Field E] [Algebra F E]
    (T : CommAlgCat.{u} F ⥤ GrpCat.{u}) (πa : (E ≃ₐ[F] E) →* W ⋊[φ] O)
    (actT : W ⋊[φ] O →* Aut T) (h : ∀ σ, actT (πa σ) = 1) (R : CommAlgCat.{u} F)
    (x : T.obj R) :
    ∃ y : (pointedTorusJ E T πa actT).obj R,
      Subtype.val (p := (· ∈ galoisTwistFormPoints E πa actT R)) y =
      (T.map ((λ_ R).inv ≫ (CommAlgCat.ofHom (Algebra.ofId F E) ▷ R))).hom x := by
  refine ⟨⟨_, Subgroup.mem_iInf.mpr fun σ => ?_⟩, rfl⟩
  have h1 : CommAlgCat.ofHom (Algebra.ofId F E) ≫ CommAlgCat.ofHom σ.toAlgHom =
      CommAlgCat.ofHom (Algebra.ofId F E) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hid : ∀ Y, (1 : Aut T).hom.app Y = 𝟙 _ := fun _ => rfl
  show (T.map (CommAlgCat.ofHom σ.toAlgHom ▷ R) ≫ (actT (πa σ)).hom.app _).hom
    ((T.map ((λ_ R).inv ≫ (CommAlgCat.ofHom (Algebra.ofId F E) ▷ R))).hom x) = MonoidHom.id _ _
  rw [h σ, hid, Category.comp_id, ← MonoidHom.comp_apply, ← GrpCat.hom_comp,
    ← T.map_comp, Category.assoc, ← comp_whiskerRight, h1]
  rfl

end Pointed

section Tamagawa

variable {F : Type u} [Field F]

/-- Degenerate case: if `J(F) → J(𝔸)` is onto a finite discrete `J(𝔸)` with counting measure,
the quotient is a point and `τ(J) = 1` (fails for `μ(J(𝔸))`, which is `|J(𝔸)|`).
Catalogue: nt-def-tamagawa-number-2. -/
theorem tamagawaNumber_eq_one_of_surjective (J : CommAlgCat.{u} F ⥤ GrpCat.{u}) (𝔸 : Type u)
    [CommRing 𝔸] [Algebra F 𝔸] [MeasurableSpace (J.obj (CommAlgCat.of F 𝔸))]
    [DiscreteMeasurableSpace (J.obj (CommAlgCat.of F 𝔸))] [Finite (J.obj (CommAlgCat.of F 𝔸))]
    (hs : Function.Surjective (J.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸))).hom) :
    tamagawaNumber J 𝔸 Measure.count = 1 := by
  have : MeasurableConstSMul (J.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸))).hom.range
      (J.obj (CommAlgCat.of F 𝔸)) := ⟨fun _ => Measurable.of_discrete⟩
  have : SMulInvariantMeasure (J.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸))).hom.range
      (J.obj (CommAlgCat.of F 𝔸)) Measure.count := ⟨fun c s _ => by
    rw [Set.preimage_smul, ← Set.image_smul]
    exact Measure.count_injective_image (f := fun x => c⁻¹ • x) (MulAction.toPerm c⁻¹).injective s⟩
  have hfd : IsFundamentalDomain (J.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸))).hom.range
      ({1} : Set (J.obj (CommAlgCat.of F 𝔸))) Measure.count :=
    IsFundamentalDomain.mk' MeasurableSet.of_discrete.nullMeasurableSet fun x =>
      ⟨⟨x⁻¹, MonoidHom.mem_range.2 (hs x⁻¹)⟩, show x⁻¹ * x = 1 from inv_mul_cancel x,
        fun g (hg : (g : J.obj (CommAlgCat.of F 𝔸)) * x = 1) =>
          Subtype.ext (eq_inv_of_mul_eq_one_left hg)⟩
  exact (hfd.covolume_eq_volume Measure.count).trans (Measure.count_singleton 1)

/-- If `J(F) → J(𝔸)` is trivial, `J(𝔸)` itself is a fundamental domain and `τ(J) = μ(J(𝔸))`
(fails for a volume that ignores the fundamental domain, e.g. a constant or `μ` of a point).
Catalogue: nt-def-tamagawa-number-2. -/
theorem tamagawaNumber_eq_measure_univ (J : CommAlgCat.{u} F ⥤ GrpCat.{u}) (𝔸 : Type u)
    [CommRing 𝔸] [Algebra F 𝔸] [MeasurableSpace (J.obj (CommAlgCat.of F 𝔸))]
    (μ : Measure (J.obj (CommAlgCat.of F 𝔸)))
    (h : ∀ x, (J.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸))).hom x = 1) :
    tamagawaNumber J 𝔸 μ = μ Set.univ := by
  set H := (J.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸))).hom.range
  have hH : ∀ g : H, g = 1 := fun ⟨_, x, hx⟩ => Subtype.ext (hx ▸ h x)
  have : Subsingleton H := ⟨fun a b => (hH a).trans (hH b).symm⟩
  have : MeasurableConstSMul H (J.obj (CommAlgCat.of F 𝔸)) := ⟨fun g => by
    rw [hH g]; simp only [one_smul]; exact measurable_id⟩
  have : SMulInvariantMeasure H (J.obj (CommAlgCat.of F 𝔸)) μ := ⟨fun g s _ => by
    rw [hH g]; simp only [one_smul]; rfl⟩
  have hfd : IsFundamentalDomain H (Set.univ : Set (J.obj (CommAlgCat.of F 𝔸))) μ :=
    IsFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun x =>
      ⟨1, trivial, fun g _ => hH g⟩
  exact hfd.covolume_eq_volume μ

end Tamagawa

end AlgebraicGroup.StableConjugacySanity

namespace GaloisCohomology.StableConjugacySanity

variable {Γ 𝒢 X : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] (ρ : Γ →* MulAut 𝒢)
  [MulAction 𝒢 X] (ρX : Γ →* Equiv.Perm X)

/-- The trivial cocycle `σ ↦ 1`, valued in any `S`. -/
def oneCocycle (S : Subgroup 𝒢) : cocycles ρ S :=
  ⟨1, by exact IsLocallyConstant.const 1, fun _ => S.one_mem, fun σ τ => by simp⟩

/-- `H¹(Γ, S) → H¹(Γ, S')` sends the class of `c` to the class of `c`.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
theorem map_mk {S S' : Subgroup 𝒢} (h : S ≤ S') (c : cocycles ρ S) :
    H1.map ρ h (Quotient.mk (cohomologous ρ S) c) =
      Quotient.mk (cohomologous ρ S') ⟨c.1, c.2.1, fun σ => h (c.2.2.1 σ), c.2.2.2⟩ := rfl

/-- Base point: `inv(γ₀, γ₀)` contains the trivial class (transporter `g = 1`).
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
theorem one_mem_stableInv_self (γ₀ : X) :
    Quotient.mk (cohomologous ρ _) (oneCocycle ρ (MulAction.stabilizer 𝒢 γ₀)) ∈
      stableInv ρ γ₀ γ₀ :=
  ⟨_, rfl, 1, one_smul 𝒢 γ₀, fun σ => show (1 : 𝒢) = 1⁻¹ * ρ σ 1 by simp⟩

/-- `inv(γ₀, γ)` does not depend on the transporter: it has at most one element (fails for
`σ(g) g⁻¹` and for a relation without `a ∈ I_{γ₀}`).
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
theorem stableInv_subsingleton (γ₀ γ : X) : (stableInv ρ γ₀ γ).Subsingleton := by
  rintro _ ⟨c, rfl, g, hg, hc⟩ _ ⟨c', rfl, g', hg', hc'⟩
  apply Quotient.sound
  refine ⟨g⁻¹ * g', ?_, fun σ => ?_⟩
  · show (g⁻¹ * g') • γ₀ = γ₀
    rw [mul_smul, hg', ← hg, inv_smul_smul]
  · rw [hc' σ, hc σ, map_mul, map_inv]; group

/-- The image of `inv(γ₀, γ)` in `H¹(F, G)` is trivial.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
theorem map_stableInv_eq_one {γ₀ γ : X} {x : H1 ρ (MulAction.stabilizer 𝒢 γ₀)}
    (hx : x ∈ stableInv ρ γ₀ γ) :
    H1.map ρ le_top x = Quotient.mk (cohomologous ρ ⊤) (oneCocycle ρ ⊤) := by
  obtain ⟨c, rfl, g, -, hc⟩ := hx
  exact (map_mk ρ le_top c).trans (Quotient.sound ⟨g⁻¹, trivial, fun σ => by
    show (1 : 𝒢) = g⁻¹⁻¹ * c.1 σ * ρ σ g⁻¹
    rw [hc σ, map_inv]; group⟩)

section Agreement

/-- `⊤`-valued cocycles are the cocycles of `Endoscopy.Basic`. -/
def cocyclesTopEquiv : cocycles ρ ⊤ ≃ galoisCocycles Γ 𝒢 ρ where
  toFun c := ⟨c.1, c.2.1, c.2.2.2⟩
  invFun c := ⟨c.1, c.2.1, fun _ => trivial, c.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `H1 ρ ⊤ ≃ GaloisH1 Γ 𝒢 ρ`, the identity on cocycles. -/
def h1TopEquiv : H1 ρ ⊤ ≃ GaloisH1 Γ 𝒢 ρ :=
  Quotient.congr (cocyclesTopEquiv ρ) fun _ _ =>
    ⟨fun ⟨a, _, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨a, trivial, e⟩⟩

/-- Agreement: `H1 ρ ⊤` is `GaloisH1 Γ 𝒢 ρ` of `Canon.RepresentationTheory.Endoscopy.Basic`,
through the identity on cocycles (fails if `cohomologous ρ ⊤` were another relation).
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
theorem exists_h1_top_equiv : ∃ e : H1 ρ ⊤ ≃ GaloisH1 Γ 𝒢 ρ, ∀ c : cocycles ρ ⊤,
    e (Quotient.mk _ c) = Quotient.mk _ (⟨c.1, c.2.1, c.2.2.2⟩ : galoisCocycles Γ 𝒢 ρ) :=
  ⟨h1TopEquiv ρ, fun _ => rfl⟩

/-- Agreement: under `H1 ρ ⊤ ≃ GaloisH1`, `kerOne` corresponds to `GaloisLocalisation.kerOne`.
Catalogue: nt-def-tate-shafarevich-set. -/
theorem mem_kerOne_iff (L : GaloisLocalisation Γ 𝒢 ρ) (x : H1 ρ ⊤) :
    x ∈ kerOne ρ L.ρv L.i L.j ↔ h1TopEquiv ρ x ∈ L.kerOne := by
  constructor
  · rintro ⟨c, rfl, hc⟩
    exact ⟨cocyclesTopEquiv ρ c, rfl, hc⟩
  · rintro ⟨c, hc, hv⟩
    refine ⟨(cocyclesTopEquiv ρ).symm c, (h1TopEquiv ρ).injective ?_, hv⟩
    exact hc

end Agreement

section Functor

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {L : Type u} [Field L]
  [Algebra k L] {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ'] (ρL : Γ' →* (L ≃ₐ[k] L))

/-- `Aut_k(L)` acts on `G(L)` through `G.map`, `σ • g = G(σ) g`. -/
def mapAut : (L ≃ₐ[k] L) →* MulAut (G.obj (CommAlgCat.of k L)) where
  toFun σ := (G.mapIso (CommAlgCat.isoMk σ)).groupIsoToMulEquiv
  map_one' := by
    ext x
    change (G.map (CommAlgCat.ofHom (AlgEquiv.refl : L ≃ₐ[k] L).toAlgHom)).hom x = x
    rw [show CommAlgCat.ofHom (AlgEquiv.refl : L ≃ₐ[k] L).toAlgHom = 𝟙 (CommAlgCat.of k L) from
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), G.map_id]
    rfl
  map_mul' σ τ := by
    ext x
    change (G.map (CommAlgCat.ofHom (σ * τ).toAlgHom)).hom x = (G.map (CommAlgCat.ofHom
      σ.toAlgHom)).hom ((G.map (CommAlgCat.ofHom τ.toAlgHom)).hom x)
    rw [show CommAlgCat.ofHom (σ * τ).toAlgHom = CommAlgCat.ofHom τ.toAlgHom ≫
      CommAlgCat.ofHom σ.toAlgHom from CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), G.map_comp]
    rfl

/-- Agreement: for `𝒢 = G(L)` with `Γ` acting through `G.map`, the `⊤`-valued cocycles are
the locally constant `AlgebraicGroup.IsCocycle`s of `Canon.NumberTheory.ArithmeticDuality.Torus`.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
theorem mem_cocycles_top_iff (a : Γ' → G.obj (CommAlgCat.of k L)) :
    a ∈ cocycles ((mapAut G).comp ρL) ⊤ ↔ IsLocallyConstant a ∧ AlgebraicGroup.IsCocycle G ρL a :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ => trivial, h.2⟩⟩

/-- Agreement: for `𝒢 = G(L)` with `Γ` acting through `G.map`, `cohomologous ρ ⊤` is
`AlgebraicGroup.Cohomologous` of `Canon.NumberTheory.ArithmeticDuality.Torus`.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
theorem cohomologous_top_iff (c c' : cocycles ((mapAut G).comp ρL) ⊤) :
    (cohomologous ((mapAut G).comp ρL) ⊤).r c c' ↔ AlgebraicGroup.Cohomologous G ρL c.1 c'.1 :=
  ⟨fun ⟨a, _, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨a, trivial, e⟩⟩

end Functor

/-- The base point `(E₀, γ₀)` has trivial invariant relative to itself.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
theorem one_mem_lieQuotientInv_basepoint (γ₀ : X) (hγ₀ : ∀ σ, ρX σ γ₀ = γ₀) :
    Quotient.mk (cohomologous ρ _) (oneCocycle ρ (MulAction.stabilizer 𝒢 γ₀)) ∈
      lieQuotientInv ρ ρX γ₀ (basepoint ρ ρX γ₀ hγ₀) :=
  ⟨_, rfl, 1, one_smul 𝒢 γ₀, fun σ => show (1 : 𝒢) = 1⁻¹ * 1 * ρ σ 1 by simp⟩

/-- The invariant is constant on isomorphism classes of `[𝔤/G](F)` (fails for the opposite
change of trivialisation `σ(h) c(σ) h⁻¹`, and for an invariant that forgets `c`).
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
theorem lieQuotientInv_subset_of_hom {p q : LieQuotient ρ ρX} (f : p ⟶ q) (γ₀ : X) :
    lieQuotientInv ρ ρX γ₀ p ⊆ lieQuotientInv ρ ρX γ₀ q := by
  obtain ⟨g, hg⟩ := f.hom
  have hg' : g • p.1 = q.1 := hg
  rintro _ ⟨c, rfl, h, hh, hc⟩
  refine ⟨c, rfl, g * h,
    (mul_smul g h γ₀).trans ((congrArg (g • ·) hh).trans (congrArg TwistedPair.φ hg')),
    fun σ => ?_⟩
  have hq : q.1.c σ = g * p.1.c σ * (ρ σ g)⁻¹ := congrArg (fun y => y.c σ) hg'.symm
  rw [hc σ, hq, map_mul]; group

/-- An object whose torsor is trivial has a rational point `φ ∈ 𝔤(F)` (fails if objects were
pairs with `φ` rational for the untwisted action, or with no condition at all).
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
theorem rational_of_trivial_torsor (p : LieQuotientObj ρ ρX) (hp : p.1.c = 1) (σ : Γ) :
    ρX σ p.1.φ = p.1.φ := by
  have h := p.2.2 σ
  rw [hp, Pi.one_apply, one_smul] at h
  exact h

/-- `[χ]` sends the base point `(E₀, ε(a))` to `χ(ε(a))`.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
theorem chevalleyFunctor_obj_basepoint {C : Type*} (χ : X → C)
    (hχ : ∀ (g : 𝒢) x, χ (g • x) = χ x) (γ₀ : X) (hγ₀ : ∀ σ, ρX σ γ₀ = γ₀) :
    (chevalleyFunctor ρ ρX χ hχ).obj (basepoint ρ ρX γ₀ hγ₀) = ⟨χ γ₀⟩ := rfl

section Places

variable {V : Type*} {Γv 𝒢v : V → Type*} [∀ v, Group (Γv v)] [∀ v, Group (𝒢v v)]
  (ρv : ∀ v, Γv v →* MulAut (𝒢v v)) (i : ∀ v, Γv v →* Γ) (j : ∀ v, 𝒢 →* 𝒢v v)

/-- Degenerate case: with no places every class is locally trivial (fails for ⸢some place⸣).
Catalogue: nt-def-tate-shafarevich-set. -/
theorem kerOne_eq_univ_of_isEmpty [IsEmpty V] : kerOne ρ ρv i j = Set.univ :=
  Set.eq_univ_of_forall fun x => Quotient.inductionOn x fun c => ⟨c, rfl, isEmptyElim⟩

/-- The trivial torsor lies in `ker¹`.
Catalogue: nt-def-tate-shafarevich-set. -/
theorem one_mem_kerOne :
    Quotient.mk (cohomologous ρ ⊤) (oneCocycle ρ ⊤) ∈ kerOne ρ ρv i j :=
  ⟨_, rfl, fun v => ⟨1, fun σ => show j v 1 = 1⁻¹ * ρv v σ 1 by simp⟩⟩

/-- A place at which localisation is an isomorphism kills `ker¹`. (This would fail under other
readings of "locally trivial", for instance one that ignored the coboundary witness `b`.)
Catalogue: nt-def-tate-shafarevich-set. -/
theorem kerOne_eq_one_of_iso (v₀ : V) (hi : Function.Surjective (i v₀))
    (hj : Function.Bijective (j v₀)) (heq : ∀ σ a, j v₀ (ρ (i v₀ σ) a) = ρv v₀ σ (j v₀ a))
    {x : H1 ρ ⊤} (hx : x ∈ kerOne ρ ρv i j) :
    x = Quotient.mk (cohomologous ρ ⊤) (oneCocycle ρ ⊤) := by
  obtain ⟨c, rfl, hc⟩ := hx
  obtain ⟨b, hb⟩ := hc v₀
  obtain ⟨a, rfl⟩ := hj.2 b
  have hτ : ∀ τ, c.1 τ = a⁻¹ * ρ τ a := fun τ => by
    obtain ⟨σ, rfl⟩ := hi τ
    apply hj.1
    rw [hb σ, map_mul, map_inv, heq]
  apply Quotient.sound
  refine ⟨a⁻¹, trivial, fun τ => ?_⟩
  show (1 : 𝒢) = a⁻¹⁻¹ * c.1 τ * ρ τ a⁻¹
  rw [hτ, map_inv]; group

/-- Kottwitz: every value of `inv(γ₀, γ)`, `γ ∈ 𝔤_ξ(F)`, maps to `ξ` in `H¹(F, G)`, hence into
`ker¹(F, G)` (fails for the untwisted `inv(γ₀, γ)`, whose image is trivial).
Catalogue: nt-def-kottwitz-invariant-2. -/
theorem map_kottwitzInvariant {C : Type*} (χ : X → C) (γ₀ : X)
    (p : {p : LieQuotientObj ρ ρX // χ p.1.φ = χ γ₀ ∧
      Quotient.mk (cohomologous ρ ⊤) ⟨p.1.c, p.2.1⟩ ∈ kerOne ρ ρv i j})
    {x : H1 ρ (MulAction.stabilizer 𝒢 γ₀)}
    (hx : x ∈ kottwitzInvariant ρ ρX ρv i j χ γ₀ p) :
    H1.map ρ le_top x = Quotient.mk (cohomologous ρ ⊤) ⟨p.1.1.c, p.1.2.1⟩ ∧
      H1.map ρ le_top x ∈ kerOne ρ ρv i j := by
  obtain ⟨c, rfl, h, -, hc⟩ := hx
  have e : H1.map ρ le_top (Quotient.mk (cohomologous ρ _) c) =
      Quotient.mk (cohomologous ρ ⊤) ⟨p.1.1.c, p.1.2.1⟩ :=
    (map_mk ρ le_top c).trans (Quotient.sound ⟨h⁻¹, trivial, fun σ => by
      show p.1.1.c σ = h⁻¹⁻¹ * c.1 σ * ρ σ h⁻¹
      rw [hc σ, map_inv]; group⟩)
  refine ⟨e, ?_⟩
  rw [e]
  exact p.2.2

/-- Degenerate case: the base point `(E₀, γ₀)`, a `Γ`-fixed `γ₀` with trivial torsor (in `ker¹`),
has the trivial class of `H¹(F, I_{γ₀})` among its invariants (fails for an invariant that drops
the transporter `h = 1`, or that twists the base point's trivial cocycle away from `1`).
Catalogue: nt-def-kottwitz-invariant-2. -/
theorem one_mem_kottwitzInvariant_basepoint {C : Type*} (χ : X → C) (γ₀ : X)
    (hγ₀ : ∀ σ, ρX σ γ₀ = γ₀) :
    Quotient.mk (cohomologous ρ _) (oneCocycle ρ (MulAction.stabilizer 𝒢 γ₀)) ∈
      kottwitzInvariant ρ ρX ρv i j χ γ₀
        ⟨basepoint ρ ρX γ₀ hγ₀, rfl, one_mem_kerOne ρ ρv i j⟩ :=
  one_mem_lieQuotientInv_basepoint ρ ρX γ₀ hγ₀

/-- Kottwitz: every class `α ∈ H¹(F, I_{γ₀})` whose image in `H¹(F, G)` is `ξ ∈ ker¹(F, G)` is the
invariant of an object of `[𝔤/G](F)` of class `ξ` over `χ(γ₀)` (surjectivity onto the fibre over
`ξ`; fails for the untwisted `inv(γ₀, φ)`, whose values all map to the trivial class).
Catalogue: nt-def-kottwitz-invariant-2. -/
theorem kottwitzInvariant_surjective {C : Type*} (χ : X → C) (γ₀ : X) (hγ₀ : ∀ σ, ρX σ γ₀ = γ₀)
    (ξ : H1 ρ ⊤) (hξ : ξ ∈ kerOne ρ ρv i j) (α : H1 ρ (MulAction.stabilizer 𝒢 γ₀))
    (hα : H1.map ρ le_top α = ξ) :
    ∃ p, Quotient.mk (cohomologous ρ ⊤) ⟨p.1.1.c, p.1.2.1⟩ = ξ ∧
      α ∈ kottwitzInvariant ρ ρX ρv i j χ γ₀ p := by
  induction α using Quotient.inductionOn with
  | h c =>
    subst hα
    refine ⟨⟨⟨⟨c.1, γ₀⟩, ⟨c.2.1, fun _ => trivial, c.2.2.2⟩, fun σ => ?_⟩, rfl, hξ⟩, rfl,
      c, rfl, 1, one_smul _ _, fun σ => ?_⟩
    · show c.1 σ • ρX σ γ₀ = γ₀
      rw [hγ₀ σ]
      exact c.2.2.1 σ
    · show c.1 σ = 1⁻¹ * c.1 σ * ρ σ 1
      simp only [inv_one, one_mul, map_one, mul_one]

end Places

end GaloisCohomology.StableConjugacySanity
