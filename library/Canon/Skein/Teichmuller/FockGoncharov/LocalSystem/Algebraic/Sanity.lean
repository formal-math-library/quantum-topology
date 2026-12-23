import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.Algebraic
import Canon.Lemmas.ComplementaryLemmas.Torsor.Groupoid
import Canon.Lemmas.ComplementaryLemmas.Torsor.Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section

namespace GLocalSystem.AlgebraicSanity

open CategoryTheory

/-- The monodromic stack over the test algebras is no groupoid: over the point, the trivial
`GL₁`-representation over `ℚ` maps to the trivial one over `ℚ × ℚ` along the diagonal `ℚ → ℚ × ℚ`,
and this morphism has no inverse (`ℚ × ℚ ≇ ℚ`). Catches the groupoid `Hom(π₁, G)/G` of one group
of points `G = 𝒢(ℚ)` in place of the prestack over all `ℚ`-algebras.
Catalogue: qt-def-monodromic-and-de-rham-algebraic-structures-on-the-moduli-st. -/
theorem exists_not_isIso_monodromicAlgebraicStack :
    ∃ (a b : monodromicAlgebraicStack (AlgebraicGeometry.Space.generalLinear 1) PUnit PUnit.unit)
      (m : a ⟶ b), ¬ IsIso m := by
  refine ⟨⟨CommAlgCat.of ℚ ℚ, 1⟩, ⟨CommAlgCat.of ℚ (ℚ × ℚ), 1⟩,
    ⟨CommAlgCat.ofHom (Algebra.ofId ℚ (ℚ × ℚ)), 1, fun γ => ?_⟩, fun h => ?_⟩
  · change 1 * _ = 1 * 1
    rw [MonoidHom.one_apply, map_one]
  · have h1 := congrArg (fun φ : CommAlgCat.of ℚ (ℚ × ℚ) ⟶ CommAlgCat.of ℚ (ℚ × ℚ) =>
      φ.hom ((1, 0) : ℚ × ℚ))
      (IsIso.inv_hom_id ((AlgebraicGeometry.Space.CharacterStack.proj _ _).map
        (⟨CommAlgCat.ofHom (Algebra.ofId ℚ (ℚ × ℚ)), 1, fun γ => by
          change 1 * _ = 1 * 1
          rw [MonoidHom.one_apply, map_one]⟩ : (⟨CommAlgCat.of ℚ ℚ, 1⟩ :
            monodromicAlgebraicStack (AlgebraicGeometry.Space.generalLinear 1) PUnit
              PUnit.unit) ⟶ ⟨CommAlgCat.of ℚ (ℚ × ℚ), 1⟩)))
    change algebraMap ℚ (ℚ × ℚ) _ = ((1, 0) : ℚ × ℚ) at h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact one_ne_zero (h2.symm.trans h3)

end GLocalSystem.AlgebraicSanity

namespace FramedRepresentation.AlgebraicSanity

open CategoryTheory Opposite

/-- The multiplicative group `𝔾_m : R ↦ Rˣ` over `ℚ`. -/
def unitsQ : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)
  map_id _ := GrpCat.ext fun _ => Units.ext rfl
  map_comp _ _ := GrpCat.ext fun _ => Units.ext rfl

/-- The total space `𝒢 × Y` of the split torsor over `Y`. -/
abbrev splitTot (𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (Y : CommAlgCat.{0} ℚ ⥤ Type) :
    CommAlgCat.{0} ℚ ⥤ Type where
  obj R := 𝒢.obj R × Y.obj R
  map f := TypeCat.ofHom fun p => ((𝒢.map f).hom p.1, Y.map f p.2)
  map_id R := by
    ext p
    · change (𝒢.map (𝟙 R)).hom p.1 = p.1
      rw [𝒢.map_id]
      rfl
    · change Y.map (𝟙 R) p.2 = p.2
      rw [Y.map_id]
      rfl
  map_comp f f' := by
    ext p
    · change (𝒢.map (f ≫ f')).hom p.1 = (𝒢.map f').hom ((𝒢.map f).hom p.1)
      rw [𝒢.map_comp]
      rfl
    · change Y.map (f ≫ f') p.2 = Y.map f' (Y.map f p.2)
      rw [Y.map_comp]
      rfl

/-- `𝒢` acts on `𝒢 × Y` by left multiplication on the first factor. -/
instance splitTotMulAction (𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (Y : CommAlgCat.{0} ℚ ⥤ Type)
    (R : CommAlgCat.{0} ℚ) : MulAction (𝒢.obj R) (𝒢.obj R × Y.obj R) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

/-- The projection `𝒢 × Y → Y`. -/
def splitProj (𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (Y : CommAlgCat.{0} ℚ ⥤ Type) :
    splitTot 𝒢 Y ⟶ Y where
  app R := TypeCat.ofHom Prod.snd
  naturality R S f := by ext; rfl

/-- The split torsor `𝒢 × Y → Y` is a `𝒢`-torsor. -/
theorem isTorsor_splitProj (𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (Y : CommAlgCat.{0} ℚ ⥤ Type) :
    AlgebraicGeometry.Prestack.IsTorsor 𝒢 (splitProj 𝒢 Y) where
  map_smul f g e := Prod.ext (map_mul (𝒢.map f).hom g e.1) rfl
  app_smul g e := rfl
  locallyTrivial R x := by
    refine ⟨R, 𝟙 R, ?_, (1, x), ?_, fun S ψ e he => ⟨e.1, ?_, fun g hg => ?_⟩⟩
    · show (algebraMap R R).FaithfullyFlat
      exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
    · show x = Y.map (𝟙 R) x
      rw [Y.map_id]
      rfl
    · have he' : e.2 = Y.map ψ x := by rw [Category.id_comp] at he; exact he
      exact Prod.ext (show e.1 * (𝒢.map ψ).hom 1 = e.1 by rw [map_one, mul_one]) he'.symm
    · have h1 := congrArg Prod.fst hg
      change g * (𝒢.map ψ).hom 1 = e.1 at h1
      rwa [map_one, mul_one] at h1

/-- The framed representations with `g = n = 0` and no flags form one point. -/
theorem eq_of_empty {G : Type} [Group G] {B : Subgroup G}
    (r r' : FramedRepresentation G B 0 0 (Empty.elim : Empty → Option (Fin 0))) : r = r' :=
  FramedRepresentation.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
    (funext fun i => Fin.elim0 i) (funext fun j => Empty.elim j)

/-- The empty framed representation into `G`. -/
def emptyRep (G : Type) [Group G] (B : Subgroup G) :
    FramedRepresentation G B 0 0 (Empty.elim : Empty → Option (Fin 0)) where
  α := Fin.elim0
  β := Fin.elim0
  γ := Fin.elim0
  flag := Empty.elim
  relation := by rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, mul_one]
  mem_stabilizer j := Empty.elim j

/-- The points functor `X̃` of the surface with no generators and no flags, `𝒢 = 𝔾_m`. -/
abbrev emptyPoints : CommAlgCat.{0} ℚ ⥤ Type :=
  pointsFunctor unitsQ (fun _ => ⊤) (fun _ => le_of_eq (Subgroup.comap_top _).symm) 0 0
    (Empty.elim : Empty → Option (Fin 0))

/-- The ring `ℚ × ℚ` as a `ℚ`-algebra. -/
abbrev QQ : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (ℚ × ℚ)

/-- `X̃` is a point. -/
theorem eq_of_emptyPoints {R : CommAlgCat.{0} ℚ} (r r' : emptyPoints.obj R) : r = r' :=
  ComplementaryLemmas.ZariskiSection.ext (funext fun _ => eq_of_empty _ _)

/-- The point of `X̃`. -/
def emptyPoint (R : CommAlgCat.{0} ℚ) : emptyPoints.obj R :=
  (ComplementaryLemmas.toZariskiSheaf _).app R (emptyRep _ _)

/-- `𝔾_m` acting on the point `X̃` (the action of `pointsFunctor`). -/
instance emptyAct (R : CommAlgCat.{0} ℚ) : MulAction (unitsQ.obj R) (emptyPoints.obj R) :=
  pointsFunctor.instMulAction unitsQ (fun _ => ⊤) (fun _ => le_of_eq (Subgroup.comap_top _).symm)
    0 0 (Empty.elim : Empty → Option (Fin 0)) R

/-- The split `𝔾_m`-torsor over `Spec (ℚ × ℚ)` with its map to the point `X̃`. -/
def splitPoint : @AlgebraicGeometry.Prestack.QuotientStack ℚ _ unitsQ emptyPoints emptyAct
    QQ where
  tot := splitTot unitsQ (coyoneda.obj (op QQ))
  proj := splitProj unitsQ _
  isTorsor := isTorsor_splitProj unitsQ _
  map :=
    { app S := TypeCat.ofHom fun _ => emptyPoint S
      naturality S S' f := by ext; exact eq_of_emptyPoints _ _ }
  map_smul _ _ _ := eq_of_emptyPoints _ _

/-- Right translation by a unit `c` of `ℚ × ℚ` on the split torsor. -/
def translate (c : (ℚ × ℚ)ˣ) : splitPoint ⟶ splitPoint where
  hom :=
    { app S := TypeCat.ofHom fun p => (p.1 * (unitsQ.map p.2).hom c, p.2)
      naturality S S' f := by
        ext p
        refine Prod.ext ?_ rfl
        change (unitsQ.map f).hom p.1 * (unitsQ.map (p.2 ≫ f)).hom c =
          (unitsQ.map f).hom (p.1 * (unitsQ.map p.2).hom c)
        rw [map_mul, Functor.map_comp]
        rfl }
  hom_proj := by ext; rfl
  hom_map := by ext; exact eq_of_emptyPoints _ _
  app_smul _ g e := Prod.ext (mul_assoc g e.1 _) rfl

theorem translate_ne_one {c : (ℚ × ℚ)ˣ} (hc : c ≠ 1) : translate c ≠ 𝟙 splitPoint := fun h => by
  have h1 := congrArg (fun φ : splitPoint ⟶ splitPoint => (φ.hom.app QQ (1, 𝟙 _)).1) h
  change 1 * (unitsQ.map (𝟙 QQ)).hom c = 1 at h1
  rw [unitsQ.map_id, one_mul] at h1
  exact hc h1

theorem translate_injective {c c' : (ℚ × ℚ)ˣ} (h : translate c = translate c') : c = c' := by
  have h1 := congrArg (fun φ : splitPoint ⟶ splitPoint => (φ.hom.app QQ (1, 𝟙 _)).1) h
  change 1 * (unitsQ.map (𝟙 QQ)).hom c = 1 * (unitsQ.map (𝟙 QQ)).hom c' at h1
  rwa [unitsQ.map_id, one_mul, one_mul] at h1

theorem translate_comp_self {c : (ℚ × ℚ)ˣ} (hc : c * c = 1) :
    translate c ≫ translate c = 𝟙 splitPoint := by
  refine AlgebraicGeometry.Prestack.QuotientStack.Hom.ext (NatTrans.ext (funext fun S => ?_))
  ext p
  refine Prod.ext ?_ rfl
  change p.1 * (unitsQ.map p.2).hom c * (unitsQ.map p.2).hom c = p.1
  have key : ∀ (φ : QQ ⟶ S) (d : unitsQ.obj QQ), d * d = 1 →
      (unitsQ.map φ).hom d * (unitsQ.map φ).hom d = 1 := fun φ d hd => by
    rw [← map_mul, hd, map_one]
  rw [mul_assoc]
  exact (congrArg (p.1 * ·) (key p.2 c hc)).trans (mul_one _)

/-- The unit `(-1, 1)` of `ℚ × ℚ`. -/
def unitFst : (ℚ × ℚ)ˣ := ⟨(-1, 1), (-1, 1), by norm_num, by norm_num⟩

/-- The unit `(1, -1)` of `ℚ × ℚ`. -/
def unitSnd : (ℚ × ℚ)ˣ := ⟨(1, -1), (1, -1), by norm_num, by norm_num⟩

/-- The moduli stack `X_{G,Ŝ} = [X̃_{G,Ŝ}/G]` over `ℚ`-algebras sees the test algebra: for the
surface with no generators and no flags (`X̃` a point) and `G = 𝔾_m`, the split torsor over
`Spec (ℚ × ℚ)` has two distinct non-identity automorphisms of order two (translations by
`(-1, 1)` and `(1, -1)`). Catches the action groupoid `X̃(ℚ)//G(ℚ)` of one group of points, taken
at every algebra: `ℚˣ` has one element of order two, `-1`.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem exists_two_involutions_algebraicStack :
    ∃ (a : ((algebraicStack
        ({ obj := fun R => GrpCat.of Rˣ
           map := fun f => GrpCat.ofHom (Units.map f.hom.toMonoidHom)
           map_id := fun _ => GrpCat.ext fun _ => Units.ext rfl
           map_comp := fun _ _ => GrpCat.ext fun _ => Units.ext rfl } :
          CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
        (fun _ => ⊤) (fun _ => le_of_eq (Subgroup.comap_top _).symm) 0 0
        (Empty.elim : Empty → Option (Fin 0))).obj ⟨CommAlgCat.of ℚ (ℚ × ℚ)⟩))
      (m m' : a ⟶ a), m ≠ 𝟙 a ∧ m' ≠ 𝟙 a ∧ m ≠ m' ∧ m ≫ m = 𝟙 a ∧ m' ≫ m' = 𝟙 a := by
  refine ⟨splitPoint, translate unitFst, translate unitSnd,
    translate_ne_one fun h => ?_, translate_ne_one fun h => ?_,
    fun h => ?_, translate_comp_self (Units.ext ?_), translate_comp_self (Units.ext ?_)⟩
  · have h1 := congrArg (fun u : (ℚ × ℚ)ˣ => (u : ℚ × ℚ).1) h
    change (-1 : ℚ) = 1 at h1
    norm_num at h1
  · have h1 := congrArg (fun u : (ℚ × ℚ)ˣ => (u : ℚ × ℚ).2) h
    change (-1 : ℚ) = 1 at h1
    norm_num at h1
  · have h1 := congrArg (fun u : (ℚ × ℚ)ˣ => (u : ℚ × ℚ).1) (translate_injective h)
    change (-1 : ℚ) = 1 at h1
    norm_num at h1
  · exact Prod.ext (by norm_num [unitFst]) (by norm_num [unitFst])
  · exact Prod.ext (by norm_num [unitSnd]) (by norm_num [unitSnd])

/-- The `R`-points of the moduli stack form a groupoid if `𝒢` is an affine group scheme, as the
source's split reductive groups are. Catches torsors whose points need not glue.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem isIso_hom_algebraicStack {𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    [(𝒢 ⋙ forget GrpCat).IsCorepresentable] {ℬ : ∀ R, Subgroup (𝒢.obj R)}
    {hℬ : ∀ {R R'} (f : R ⟶ R'), ℬ R ≤ (ℬ R').comap (𝒢.map f).hom} {g n : ℕ} {J : Type}
    {hole : J → Option (Fin n)} {R : LocallyDiscrete (CommAlgCat.{0} ℚ)}
    {a b : (algebraicStack 𝒢 ℬ hℬ g n hole).obj R} (f : a ⟶ b) : IsIso f :=
  ComplementaryLemmas.Torsor.isIso_quotientStack_hom ComplementaryLemmas.Torsor.gluesPoints_of_isCorepresentable f

end FramedRepresentation.AlgebraicSanity

section

universe u

open CategoryTheory

namespace ComplementaryLemmas

section Gluing

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k} (F : CommAlgCat.{u} k ⥤ Type u)

/-- Over a local ring the sections of the Zariski sheaf of `F` are the points of `F`. -/
theorem toZariskiSheaf_bijective [IsLocalRing R] :
    Function.Bijective ((toZariskiSheaf F).app R) := by
  let c := IsLocalRing.closedPoint R
  have hc (f : R) (hf : f ∉ c.asIdeal) : IsUnit f := by
    by_contra h
    exact hf ((IsLocalRing.mem_maximalIdeal f).2 h)
  let b := atPrimeLift (𝟙 R) (p := c) hc
  have hb : toAtPrime c ≫ b = 𝟙 R := toAtPrime_atPrimeLift _ _
  refine ⟨fun x y h => ?_, fun s => ⟨F.map b (s.germ c), ZariskiSection.ext (funext fun p => ?_)⟩⟩
  · have h1 : F.map (toAtPrime c) x = F.map (toAtPrime c) y :=
      congrFun (congrArg ZariskiSection.germ h) c
    have h2 := congrArg (F.map b) h1
    rwa [← comp_apply, ← comp_apply, ← F.map_comp, hb, F.map_id, id_apply, id_apply] at h2
  · obtain ⟨f, hf, x, hx⟩ := s.exists_away c
    change F.map (toAtPrime p) (F.map b (s.germ c)) = s.germ p
    rw [← hx c (awayLift (toAtPrime c) (isUnit_toAtPrime hf)) (toAway_awayLift _ _),
      ← comp_apply, ← comp_apply, ← F.map_comp, ← F.map_comp]
    refine hx p _ ?_
    rw [toAway_awayLift_assoc, reassoc_of% hb]

/-- A section given near a prime by a point over `R_f` restricts to that point. -/
theorem map_toAway_eq (s : (zariskiSheaf F).obj R) {f : R}
    {x : F.obj (CommAlgCat.of k (Localization.Away f))}
    (hx : ∀ q a, toAway f ≫ a = toAtPrime q → F.map a x = s.germ q) :
    (zariskiSheaf F).map (toAway f) s = (toZariskiSheaf F).app _ x := by
  refine ZariskiSection.ext (funext fun r => ?_)
  have hf : f ∉ (PrimeSpectrum.comap (toAway f).hom.toRingHom r).asIdeal := fun h =>
    r.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_toAway f))
  change F.map (atPrimeMap (toAway f) r) (s.germ _) = F.map (toAtPrime r) x
  rw [← hx _ (awayLift (toAtPrime _) (isUnit_toAtPrime hf)) (toAway_awayLift _ _), ← comp_apply,
    ← F.map_comp]
  refine congrArg (fun a => F.map a x) ((cancel_epi (toAway f)).1 ?_)
  rw [toAway_awayLift_assoc, toAtPrime_atPrimeMap]

/-- The restriction of a section to the local ring `R_p` is its germ. -/
theorem map_toAtPrime_eq (s : (zariskiSheaf F).obj R) (p : PrimeSpectrum R) :
    (zariskiSheaf F).map (toAtPrime p) s = (toZariskiSheaf F).app _ (s.germ p) := by
  obtain ⟨f, hf, x, hx⟩ := s.exists_away p
  obtain ⟨a, ha⟩ : ∃ a, toAway f ≫ a = toAtPrime p := ⟨_, toAway_awayLift _ (isUnit_toAtPrime hf)⟩
  rw [← hx p a ha, ← ha, Functor.map_comp, comp_apply, map_toAway_eq F s hx]
  exact (NatTrans.naturality_apply (toZariskiSheaf F) a x).symm

/-- Sections that agree in every local ring are equal. -/
theorem section_ext {s t : (zariskiSheaf F).obj R}
    (h : ∀ p, (zariskiSheaf F).map (toAtPrime p) s = (zariskiSheaf F).map (toAtPrime p) t) :
    s = t := by
  refine ZariskiSection.ext (funext fun p => ?_)
  have : IsLocalRing (CommAlgCat.of k (Localization.AtPrime p.asIdeal)) :=
    inferInstanceAs (IsLocalRing (Localization.AtPrime p.asIdeal))
  exact (toZariskiSheaf_bijective F).1
    ((map_toAtPrime_eq F s p).symm.trans ((h p).trans (map_toAtPrime_eq F t p)))

/-- **Gluing**: sections over `R_{f_i}`, the `f_i` generating the unit ideal of `R`, that agree over
every algebra to which two of them restrict, come from exactly one section over `R`. -/
theorem existsUnique_section {ι : Type*} (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (x : ∀ i, (zariskiSheaf F).obj (CommAlgCat.of k (Localization.Away (f i))))
    (hx : ∀ i j (S : CommAlgCat.{u} k) (a : CommAlgCat.of k (Localization.Away (f i)) ⟶ S)
      (b : CommAlgCat.of k (Localization.Away (f j)) ⟶ S), toAway (f i) ≫ a = toAway (f j) ≫ b →
        (zariskiSheaf F).map a (x i) = (zariskiSheaf F).map b (x j)) :
    ∃! s : (zariskiSheaf F).obj R, ∀ i, (zariskiSheaf F).map (toAway (f i)) s = x i := by
  have hi (p : PrimeSpectrum R) : ∃ i, f i ∉ p.asIdeal := by
    by_contra! h
    exact p.2.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h)))
  have hloc (p : PrimeSpectrum R) :
      IsLocalRing (CommAlgCat.of k (Localization.AtPrime p.asIdeal)) :=
    inferInstanceAs (IsLocalRing (Localization.AtPrime p.asIdeal))
  have hg (p : PrimeSpectrum R) : ∃ y, ∀ i a, toAway (f i) ≫ a = toAtPrime p →
      (toZariskiSheaf F).app _ y = (zariskiSheaf F).map a (x i) := by
    obtain ⟨i, hi⟩ := hi p
    obtain ⟨a, ha⟩ : ∃ a, toAway (f i) ≫ a = toAtPrime p :=
      ⟨_, toAway_awayLift _ (isUnit_toAtPrime hi)⟩
    obtain ⟨y, hy⟩ := (toZariskiSheaf_bijective F).2 ((zariskiSheaf F).map a (x i))
    exact ⟨y, fun j b hb => hy.trans (hx i j _ a b (ha.trans hb.symm))⟩
  choose g hg using hg
  let s : (zariskiSheaf F).obj R := ⟨g, fun p => by
    obtain ⟨i, hi⟩ := hi p
    obtain ⟨a, ha⟩ : ∃ a, toAway (f i) ≫ a = toAtPrime p :=
      ⟨_, toAway_awayLift _ (isUnit_toAtPrime hi)⟩
    obtain ⟨h, hh, y, hy⟩ := (x i).exists_away
      (PrimeSpectrum.comap a.hom.toRingHom (IsLocalRing.closedPoint _))
    have hah : IsUnit (a.hom h) := by
      by_contra h'
      exact hh ((IsLocalRing.mem_maximalIdeal _).2 h')
    obtain ⟨⟨r, m⟩, hrm : h * (toAway (f i)).hom m = (toAway (f i)).hom r⟩ :=
      IsLocalization.surj (.powers (f i)) h
    have hm {S : CommAlgCat.{u} k} (b : CommAlgCat.of k (Localization.Away (f i)) ⟶ S) :
        IsUnit (b.hom ((toAway (f i)).hom m)) :=
      (IsLocalization.map_units (Localization.Away (f i)) m).map b.hom
    have hr : r ∉ p.asIdeal := by
      refine (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) _ r).1 ?_
      have h1 := hah.mul (hm a)
      rw [← map_mul, hrm] at h1
      rwa [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, ha] at h1
    let c := awayLift (toAway (f i * r)) (f := f i)
      (isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact isUnit_toAway (f i * r)))
    have hc : toAway (f i) ≫ c = toAway (f i * r) := toAway_awayLift _ _
    have hch : IsUnit (c.hom h) := by
      refine isUnit_of_mul_isUnit_left (y := c.hom ((toAway (f i)).hom m)) ?_
      rw [← map_mul, hrm, ← AlgHom.comp_apply, ← CommAlgCat.hom_comp, hc]
      exact isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact isUnit_toAway (f i * r))
    refine ⟨f i * r, fun h' => (p.2.mem_or_mem h').elim hi hr, F.map (awayLift c hch) y,
      fun q b hb => (toZariskiSheaf_bijective F).1 ?_⟩
    rw [hg q i (toAway h ≫ awayLift c hch ≫ b) (by rw [toAway_awayLift_assoc, reassoc_of% hc, hb]),
      Functor.map_comp, comp_apply, map_toAway_eq F (x i) hy]
    have h2 := NatTrans.naturality_apply (toZariskiSheaf F) (awayLift c hch ≫ b) y
    rwa [F.map_comp, comp_apply] at h2⟩
  have hs (p : PrimeSpectrum R) (i : ι) (a) (ha : toAway (f i) ≫ a = toAtPrime p) :
      (zariskiSheaf F).map (toAtPrime p) s = (zariskiSheaf F).map a (x i) :=
    (map_toAtPrime_eq F s p).trans (hg p i a ha)
  refine ⟨s, fun i => section_ext F fun r => ?_, fun t ht => section_ext F fun p => ?_⟩
  · have hr : f i ∉ (PrimeSpectrum.comap (toAway (f i)).hom.toRingHom r).asIdeal := fun h =>
      r.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_toAway (f i)))
    obtain ⟨a, ha⟩ : ∃ a, toAway (f i) ≫ a = toAtPrime _ :=
      ⟨_, toAway_awayLift _ (isUnit_toAtPrime hr)⟩
    have h1 : a ≫ atPrimeMap (toAway (f i)) r = toAtPrime r :=
      (cancel_epi (toAway (f i))).1 (by rw [reassoc_of% ha, toAtPrime_atPrimeMap])
    rw [← comp_apply, ← Functor.map_comp, ← toAtPrime_atPrimeMap, Functor.map_comp, comp_apply,
      hs _ i a ha, ← comp_apply, ← Functor.map_comp, h1]
  · obtain ⟨i, hi⟩ := hi p
    obtain ⟨a, ha⟩ : ∃ a, toAway (f i) ≫ a = toAtPrime p :=
      ⟨_, toAway_awayLift _ (isUnit_toAtPrime hi)⟩
    rw [hs p i a ha, ← ha, Functor.map_comp, comp_apply, ht i]

end Gluing

end ComplementaryLemmas

end

section

open CategoryTheory

namespace FramedRepresentation.AlgebraicSanity

variable (𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (ℬ : ∀ R, Subgroup (𝒢.obj R))
  (hℬ : ∀ {R R'} (f : R ⟶ R'), ℬ R ≤ (ℬ R').comap (𝒢.map f).hom) (g n : ℕ) {J : Type}
  (hole : J → Option (Fin n)) {R : CommAlgCat.{0} ℚ}

/-- Over a field, or any local ring, the points of `X̃_{G,Ŝ}` are the framed representations of
Definition 2.2, with flags in `G/B`.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem toPointsFunctor_bijective [IsLocalRing R] :
    Function.Bijective ((toPointsFunctor 𝒢 ℬ hℬ g n hole).app R) :=
  ComplementaryLemmas.toZariskiSheaf_bijective _

/-- The points of `X̃_{G,Ŝ}` glue, as those of a variety do.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem existsUnique_point {ι : Type} (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (x : ∀ i, (pointsFunctor 𝒢 ℬ hℬ g n hole).obj (CommAlgCat.of ℚ (Localization.Away (f i))))
    (hx : ∀ i j (S : CommAlgCat.{0} ℚ) (a : CommAlgCat.of ℚ (Localization.Away (f i)) ⟶ S)
      (b : CommAlgCat.of ℚ (Localization.Away (f j)) ⟶ S),
      ComplementaryLemmas.toAway (f i) ≫ a = ComplementaryLemmas.toAway (f j) ≫ b →
        (pointsFunctor 𝒢 ℬ hℬ g n hole).map a (x i) = (pointsFunctor 𝒢 ℬ hℬ g n hole).map b (x j)) :
    ∃! s : (pointsFunctor 𝒢 ℬ hℬ g n hole).obj R,
      ∀ i, (pointsFunctor 𝒢 ℬ hℬ g n hole).map (ComplementaryLemmas.toAway (f i)) s = x i :=
  ComplementaryLemmas.existsUnique_section _ f hf x hx

/-- The action on `X̃_{G,Ŝ}(R)` extends simultaneous conjugation and translation of flags.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem toPointsFunctor_smul (x : 𝒢.obj R) (r : FramedRepresentation (𝒢.obj R) (ℬ R) g n hole) :
    (toPointsFunctor 𝒢 ℬ hℬ g n hole).app R (x • r) =
      x • (toPointsFunctor 𝒢 ℬ hℬ g n hole).app R r :=
  ComplementaryLemmas.ZariskiSection.ext (funext fun _ => mapPoints_smul _ _ x r)

/-- Flags on a disc, whose boundary loop is trivial. -/
def ofFlags {G : Type} [Group G] {B : Subgroup G} (q : J → G ⧸ B) :
    FramedRepresentation G B 0 1 (fun _ : J => none) where
  α := Fin.elim0
  β := Fin.elim0
  γ _ := 1
  flag := q
  relation := by simp
  mem_stabilizer _ _ h := by simp at h

/-- Example 1 of the source: for a disc with marked points on its boundary `X̃` is a power of the
flag variety, here over a field or local ring.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem disc_bijective [IsLocalRing R] : Function.Bijective fun q : J → 𝒢.obj R ⧸ ℬ R =>
    (toPointsFunctor 𝒢 ℬ hℬ 0 1 fun _ : J => none).app R (ofFlags q) := by
  refine (toPointsFunctor_bijective 𝒢 ℬ hℬ 0 1 fun _ : J => none).comp
    ⟨fun q q' h => congrArg FramedRepresentation.flag h, fun r => ⟨r.flag, ?_⟩⟩
  refine FramedRepresentation.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
    (funext fun i => ?_) rfl
  have h := r.relation
  rw [List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ, List.ofFn_zero,
    List.prod_singleton] at h
  rw [Subsingleton.elim i 0, h]
  rfl

end FramedRepresentation.AlgebraicSanity

namespace ComplementaryLemmas.FlagOnCircle

open FramedRepresentation Matrix

/-- `GL₂` over `ℚ`-algebras. -/
abbrev gl : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  AlgebraicGeometry.Space.generalLinear (k := CommRingCat.of ℚ) 2

/-- The upper triangular matrices. -/
def upperTriangular (R : Type*) [CommRing R] : Subgroup (GL (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp_all [Matrix.mul_apply, Fin.sum_univ_two]
  inv_mem' {g} hg := by
    simp_all [Matrix.inv_def, Matrix.adjugate_fin_two]

/-- The Borel subgroup of `GL₂`. -/
abbrev borel (R : CommAlgCat.{0} ℚ) : Subgroup (gl.obj R) := upperTriangular R

theorem borel_le {R S : CommAlgCat.{0} ℚ} (φ : R ⟶ S) :
    borel R ≤ (borel S).comap (gl.map φ).hom := by
  intro g hg
  change φ.hom ((g : GL (Fin 2) R).1 1 0) = 0
  rw [show (g : GL (Fin 2) R).1 1 0 = 0 from hg, map_zero]

/-- The matrix with columns `(a, b)` and `(-b, a)`. -/
def rot {R : Type*} [CommRing R] (a b : R) (h : IsUnit (a * a + b * b)) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mk'' !![a, -b; b, a] (by
    rw [Matrix.det_fin_two_of]
    convert h using 1
    ring)

theorem mk_rot_eq {R : Type*} [CommRing R] {a b : R} {h : IsUnit (a * a + b * b)}
    {g : GL (Fin 2) R} : (QuotientGroup.mk (rot a b h) : GL (Fin 2) R ⧸ upperTriangular R) =
      QuotientGroup.mk g ↔ a * g.1 1 0 = b * g.1 0 0 := by
  rw [QuotientGroup.eq]
  obtain ⟨l, rfl⟩ : ∃ l, g = rot a b h * l := ⟨_, (mul_inv_cancel_left _ _).symm⟩
  have h1 : a * (rot a b h * l).1 1 0 - b * (rot a b h * l).1 0 0 =
      (a * a + b * b) * l.1 1 0 := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change a * (b * _ + a * _) - b * (a * _ + -b * _) = _
    ring
  rw [inv_mul_cancel_left, ← sub_eq_zero, h1, h.mul_right_eq_zero]
  rfl

/-- One flag on a disc. -/
abbrev ofFlag {G : Type} [Group G] {B : Subgroup G} (q : G ⧸ B) :
    FramedRepresentation G B 0 1 (fun _ : Unit => none) :=
  AlgebraicSanity.ofFlags fun _ => q

/-- The continuous functions on the circle. -/
abbrev circle : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ C(Circle, ℝ)

/-- The framed representations of a disc with one flag for `GL₂`. -/
abbrev disc : CommAlgCat.{0} ℚ ⥤ Type :=
  cosetPointsFunctor gl borel borel_le 0 1 (fun _ : Unit => none)

/-- The coordinates of the circle. -/
def x : C(Circle, ℝ) := ⟨fun z => (z : ℂ).re, by fun_prop⟩

/-- The coordinates of the circle. -/
def y : C(Circle, ℝ) := ⟨fun z => (z : ℂ).im, by fun_prop⟩

theorem x_mul_x_add : x * x + y * y = 1 := by
  ext z
  have h := z.normSq_coe
  rwa [Complex.normSq_apply] at h

/-- The line of the half angle, `(1 + x, y)` off `-1` and `(y, 1 - x)` off `1`. -/
def a (i : Bool) : C(Circle, ℝ) := if i then 1 + x else y

/-- The second coordinate of the line of the half angle. -/
def b (i : Bool) : C(Circle, ℝ) := if i then y else 1 - x

theorem a_mul_b (i j : Bool) : a i * b j = b i * a j := by
  have h := x_mul_x_add
  cases i <;> cases j <;> simp only [a, b, Bool.false_eq_true, if_true, if_false] <;>
    first | ring1 | linear_combination h | linear_combination -h

theorem map_ofFlag {R S : CommAlgCat.{0} ℚ} (φ : R ⟶ S) {a b : R} (h : IsUnit (a * a + b * b))
    (h' : IsUnit (φ.hom a * φ.hom a + φ.hom b * φ.hom b)) :
    disc.map φ (ofFlag (QuotientGroup.mk (rot a b h)) :
      FramedRepresentation (gl.obj R) (borel R) 0 1 fun _ : Unit => none) =
      (ofFlag (QuotientGroup.mk (rot (φ.hom a) (φ.hom b) h')) :
        FramedRepresentation (gl.obj S) (borel S) 0 1 fun _ : Unit => none) := by
  refine FramedRepresentation.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
    (funext fun _ => map_one (gl.map φ).hom) (funext fun _ => congrArg QuotientGroup.mk ?_)
  refine Units.ext (Matrix.ext fun i j => ?_)
  change φ.hom (!![a, -b; b, a] i j) = !![φ.hom a, -φ.hom b; φ.hom b, φ.hom a] i j
  fin_cases i <;> fin_cases j <;> simp

/-- The element of `C(S¹)` whose inversion makes `(a, b)` a line with a complement. -/
def cover (i : Bool) : circle := a i * a i + b i * b i

theorem cover_add : cover true + cover false = 4 := by
  have h := x_mul_x_add
  simp only [cover, a, b, Bool.false_eq_true, if_true, if_false]
  linear_combination 2 * h

theorem isUnit_map_cover {i : Bool} {S : CommAlgCat.{0} ℚ} {φ : circle ⟶ S}
    (h : IsUnit (φ.hom (cover i))) :
    IsUnit (φ.hom (a i) * φ.hom (a i) + φ.hom (b i) * φ.hom (b i)) := by
  rwa [cover, map_add, map_mul, map_mul] at h

/-- The line of the half angle where `cover i` is invertible. -/
def localFlag (i : Bool) {S : CommAlgCat.{0} ℚ} (φ : circle ⟶ S) (h : IsUnit (φ.hom (cover i))) :
    disc.obj S :=
  (ofFlag (QuotientGroup.mk (rot (φ.hom (a i)) (φ.hom (b i)) (isUnit_map_cover h))) :
    FramedRepresentation (gl.obj S) (borel S) 0 1 fun _ : Unit => none)

theorem map_localFlag {i : Bool} {S T : CommAlgCat.{0} ℚ} {φ : circle ⟶ S} (ψ : S ⟶ T)
    (h : IsUnit (φ.hom (cover i))) :
    disc.map ψ (localFlag i φ h) = localFlag i (φ ≫ ψ) (h.map ψ.hom) :=
  map_ofFlag ψ _ (isUnit_map_cover (φ := φ ≫ ψ) (h.map ψ.hom))

theorem localFlag_eq {i j : Bool} {S : CommAlgCat.{0} ℚ} {φ ψ : circle ⟶ S} (h : φ = ψ)
    (hi : IsUnit (φ.hom (cover i))) (hj : IsUnit (ψ.hom (cover j))) :
    localFlag i φ hi = localFlag j ψ hj := by
  subst h
  refine congrArg (fun q => (ofFlag q : FramedRepresentation (gl.obj S) (borel S) 0 1
    fun _ : Unit => none)) (mk_rot_eq.2 ?_)
  change φ.hom (a i) * φ.hom (b j) = φ.hom (b i) * φ.hom (a j)
  rw [← map_mul, ← map_mul, a_mul_b]

/-- The line of the half angle, a Möbius band in the plane over the circle, is a flag over `C(S¹)`:
a point of the framed representations of a disc with one marked point, for `GL₂`. -/
theorem exists_mobius : ∃ s : (zariskiSheaf disc).obj circle, ∀ i,
     (zariskiSheaf disc).map (toAway (cover i)) s =
      (toZariskiSheaf disc).app _ (localFlag i (toAway (cover i)) (isUnit_toAway (cover i))) := by
  refine (existsUnique_section disc cover ?_ _ fun i j S c d h => ?_).exists
  · rw [Ideal.eq_top_iff_one]
    have h2 : (1 : circle) = algebraMap ℚ circle (1 / 4) * (cover true + cover false) := by
      rw [cover_add, ← map_ofNat (algebraMap ℚ circle), ← map_mul,
        show (1 / 4 * OfNat.ofNat 4 : ℚ) = 1 by norm_num, map_one]
    rw [h2]
    exact Ideal.mul_mem_left _ _ (add_mem (Ideal.subset_span ⟨_, rfl⟩) (Ideal.subset_span ⟨_, rfl⟩))
  · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, map_localFlag, map_localFlag]
    exact congrArg _ (localFlag_eq h _ _)

/-- The Möbius band has no section without zeros. -/
theorem exists_eq_zero (u v : C(Circle, ℝ))
    (h : ∀ z, ∃ i, (cover i : C(Circle, ℝ)) z ≠ 0 ∧ a i z * v z = b i z * u z) :
    ∃ z, u z = 0 ∧ v z = 0 := by
  have key (t : ℝ) : Real.cos t * v (Circle.exp (2 * t)) = Real.sin t * u (Circle.exp (2 * t)) := by
    have hx : x (Circle.exp (2 * t)) = 2 * Real.cos t ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      simp [x, Circle.coe_exp, Complex.exp_re]
    have hy : y (Circle.exp (2 * t)) = 2 * Real.sin t * Real.cos t := by
      rw [← Real.sin_two_mul]
      simp [y, Circle.coe_exp, Complex.exp_im]
    have hcs := Real.sin_sq_add_cos_sq t
    obtain ⟨i, hi, hi'⟩ := h (Circle.exp (2 * t))
    cases i
    · have ha : a false (Circle.exp (2 * t)) = 2 * Real.sin t * Real.cos t := hy
      have hb : b false (Circle.exp (2 * t)) = 2 * Real.sin t * Real.sin t := by
        change 1 - x (Circle.exp (2 * t)) = _
        rw [hx]
        linear_combination -2 * hcs
      have hne : Real.sin t ≠ 0 := by
        intro h0
        apply hi
        change a false _ * a false _ + b false _ * b false _ = 0
        rw [ha, hb, h0]
        ring
      rw [ha, hb] at hi'
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) (by linear_combination hi')
    · have ha : a true (Circle.exp (2 * t)) = 2 * Real.cos t * Real.cos t := by
        change 1 + x (Circle.exp (2 * t)) = _
        rw [hx]
        ring
      have hb : b true (Circle.exp (2 * t)) = 2 * Real.cos t * Real.sin t := by
        change y (Circle.exp (2 * t)) = _
        rw [hy]
        ring
      have hne : Real.cos t ≠ 0 := by
        intro h0
        apply hi
        change a true _ * a true _ + b true _ * b true _ = 0
        rw [ha, hb, h0]
        ring
      rw [ha, hb] at hi'
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) (by linear_combination hi')
  let l (t : ℝ) : ℝ := u (Circle.exp (2 * t)) * Real.cos t + v (Circle.exp (2 * t)) * Real.sin t
  have hl : Continuous l := by fun_prop
  have h0 : l 0 = u 1 := by simp [l]
  have h1 : l Real.pi = -u 1 := by simp [l]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range l := by
    rcases le_total (u 1) 0 with hu | hu
    · exact mem_range_of_exists_le_of_exists_ge hl ⟨0, h0.trans_le hu⟩
        ⟨Real.pi, by rw [h1]; exact neg_nonneg.2 hu⟩
    · exact mem_range_of_exists_le_of_exists_ge hl ⟨Real.pi, by rw [h1]; exact neg_nonpos.2 hu⟩
        ⟨0, by rwa [h0]⟩
  have ht' : u (Circle.exp (2 * t)) * Real.cos t + v (Circle.exp (2 * t)) * Real.sin t = 0 := ht
  refine ⟨Circle.exp (2 * t), ?_, ?_⟩
  · linear_combination Real.cos t * ht' - Real.sin t * key t -
      u (Circle.exp (2 * t)) * Real.sin_sq_add_cos_sq t
  · linear_combination Real.sin t * ht' + Real.cos t * key t -
      v (Circle.exp (2 * t)) * Real.sin_sq_add_cos_sq t

/-- For `GL₂` and a disc with one marked point, the Möbius band over the circle is a flag over
`C(S¹)` that is no coset in `GL₂(C(S¹)) ⧸ B(C(S¹))`. Catches flags that are global cosets; the lines
that they give locally would not glue.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem exists_point_ne_coset :
    ∃ s : (pointsFunctor gl borel borel_le 0 1 fun _ : Unit => none).obj circle,
      ∀ r, (toPointsFunctor gl borel borel_le 0 1 fun _ : Unit => none).app circle r ≠ s := by
  obtain ⟨s, hs⟩ := exists_mobius
  refine ⟨s, fun r (hr : (toZariskiSheaf disc).app circle r = s) => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((r : FramedRepresentation (gl.obj circle) (borel circle) 0 1 fun _ : Unit => none).flag ())
  let g' : GL (Fin 2) C(Circle, ℝ) := g
  have key (z : Circle) : ∃ i, (cover i : C(Circle, ℝ)) z ≠ 0 ∧
      a i z * g'.1 1 0 z = b i z * g'.1 0 0 z := by
    let ev : circle ⟶ CommAlgCat.of ℚ ℝ := CommAlgCat.ofHom (ContinuousMap.evalAlgHom ℚ ℝ z)
    obtain ⟨i, hi⟩ : ∃ i, (cover i : C(Circle, ℝ)) z ≠ 0 := by
      by_contra! h
      have h4 : (cover true : C(Circle, ℝ)) z + (cover false : C(Circle, ℝ)) z = 4 :=
        congrArg (fun f : C(Circle, ℝ) => f z) cover_add
      rw [h, h] at h4
      norm_num at h4
    refine ⟨i, hi, ?_⟩
    have hu : IsUnit (ev.hom (cover i)) := isUnit_iff_ne_zero.2 hi
    have h1 : disc.map ev r = localFlag i ev hu := by
      have : IsLocalRing (CommAlgCat.of ℚ ℝ) := inferInstanceAs (IsLocalRing ℝ)
      refine (toZariskiSheaf_bijective disc).1 ?_
      have hc := toAway_awayLift ev hu
      rw [NatTrans.naturality_apply, hr]
      conv_lhs => rw [← hc]
      rw [Functor.map_comp, CategoryTheory.comp_apply, hs, ← NatTrans.naturality_apply,
        map_localFlag]
      exact congrArg _ (localFlag_eq hc _ _)
    have h2 := congrArg (fun q : FramedRepresentation (gl.obj (.of ℚ ℝ)) (borel (.of ℚ ℝ)) 0 1
      fun _ : Unit => none => q.flag ()) h1
    change flagMap ev (borel_le ev) (FramedRepresentation.flag r ()) = _ at h2
    rw [← hg] at h2
    exact mk_rot_eq.1 h2.symm
  obtain ⟨z, hz, hz'⟩ := exists_eq_zero (g'.1 0 0) (g'.1 1 0) key
  have hdet : IsUnit (g'.1.det z) :=
    (Matrix.isUnits_det_units g').map (ContinuousMap.evalAlgHom ℚ ℝ z)
  rw [Matrix.det_fin_two] at hdet
  simp [hz, hz'] at hdet

end ComplementaryLemmas.FlagOnCircle

end
