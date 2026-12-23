import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.CategoryTheory.Groupoid

noncomputable section

namespace FormalGroup

variable {R : Type*} [CommRing R]

/-- An isomorphism `f : F → G` of formal group laws over `R`: a power series `f(x)` with
`f(0) = 0` and `f(F(x, y)) = G(f(x), f(y))`, together with its compositional inverse `f⁻¹(x)`
(so `f'(0)` is a unit), which then satisfies `f⁻¹(G(x, y)) = F(f⁻¹(x), f⁻¹(y))`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-groupoid-fgl-r-of-formal-group-laws. -/
@[ext]
structure Iso (F G : FormalGroup R) where
  /-- The power series `f(x)`. -/
  hom : PowerSeries R
  /-- The compositional inverse `f⁻¹(x)`. -/
  inv : PowerSeries R
  /-- `f(0) = 0`. -/
  constantCoeff_hom : hom.constantCoeff = 0
  /-- `f⁻¹(0) = 0`. -/
  constantCoeff_inv : inv.constantCoeff = 0
  /-- `f⁻¹(f(x)) = x`. -/
  inv_subst_hom : inv.subst hom = PowerSeries.X
  /-- `f(f⁻¹(x)) = x`. -/
  hom_subst_inv : hom.subst inv = PowerSeries.X
  /-- `f(F(x, y)) = G(f(x), f(y))`. -/
  map_hom : hom.subst F.toPowerSeries = G.toPowerSeries.subst
    fun i ↦ hom.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)
  /-- `f⁻¹(G(x, y)) = F(f⁻¹(x), f⁻¹(y))`. -/
  map_inv : inv.subst G.toPowerSeries = F.toPowerSeries.subst
    fun i ↦ inv.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)

/-- The identity isomorphism `f(x) = x` of a formal group law.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-groupoid-fgl-r-of-formal-group-laws. -/
def Iso.refl (F : FormalGroup R) : Iso F F :=
  have h : (PowerSeries.X : PowerSeries R).subst F.toPowerSeries = F.toPowerSeries.subst
      fun i ↦ (PowerSeries.X : PowerSeries R).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) := by
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff)]
    simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
    exact (congrFun MvPowerSeries.subst_self _).symm
  ⟨PowerSeries.X, PowerSeries.X, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_X,
    PowerSeries.X_subst _, PowerSeries.X_subst _, h, h⟩

/-- The inverse isomorphism `f⁻¹ : G → F` of `f : F → G`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-groupoid-fgl-r-of-formal-group-laws. -/
def Iso.symm {F G : FormalGroup R} (e : Iso F G) : Iso G F :=
  ⟨e.inv, e.hom, e.constantCoeff_inv, e.constantCoeff_hom, e.hom_subst_inv, e.inv_subst_hom,
    e.map_inv, e.map_hom⟩

/-- The composite `g ∘ f : F → H` of `f : F → G` and `g : G → H`, the power series `g(f(x))`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-groupoid-fgl-r-of-formal-group-laws. -/
def Iso.trans {F G H : FormalGroup R} (e : Iso F G) (e' : Iso G H) : Iso F H :=
  have hc (a : MvPowerSeries (Fin 2) R) (ha : a.constantCoeff = 0) :
      MvPowerSeries.HasSubst fun _ : Unit ↦ a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ ha
  have hs {p : PowerSeries R} (hp : p.constantCoeff = 0) : PowerSeries.HasSubst p :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hp
  have comp {A B C : FormalGroup R} (p q : PowerSeries R) (hp : p.constantCoeff = 0)
      (hq : q.constantCoeff = 0)
      (hA : p.subst A.toPowerSeries = B.toPowerSeries.subst
        fun i ↦ p.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R))
      (hB : q.subst B.toPowerSeries = C.toPowerSeries.subst
        fun i ↦ q.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) :
      PowerSeries.subst A.toPowerSeries (PowerSeries.subst p q) = C.toPowerSeries.subst
        fun i ↦ PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)
          (PowerSeries.subst p q) := by
    have hp' := PowerSeries.HasSubst.of_constantCoeff_zero' hp
    have hX (r : PowerSeries R) (hr : r.constantCoeff = 0) : MvPowerSeries.HasSubst
        fun i ↦ r.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) r hr
    have hsub (a : MvPowerSeries (Fin 2) R) (r : PowerSeries R) (ha : a.constantCoeff = 0) :
        MvPowerSeries.subst (fun i ↦ p.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R))
          (r.subst a) = r.subst (MvPowerSeries.subst
            (fun i ↦ p.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) a) :=
      MvPowerSeries.subst_comp_subst_apply (hc a ha) (hX p hp) r
    rw [PowerSeries.subst_comp_subst_apply hp'
      (PowerSeries.HasSubst.of_constantCoeff_zero A.zero_constantCoeff), hA,
      ← hsub _ _ B.zero_constantCoeff, hB, MvPowerSeries.subst_comp_subst_apply (hX q hq) (hX p hp)]
    congr 1
    funext i
    rw [PowerSeries.subst_comp_subst_apply hp' (PowerSeries.HasSubst.X i)]
    exact (hsub _ q (MvPowerSeries.constantCoeff_X i)).trans
      (congrArg (PowerSeries.subst · q) (MvPowerSeries.subst_X (hX p hp) i))
  ⟨e'.hom.subst e.hom, e.inv.subst e'.inv,
    PowerSeries.constantCoeff_subst_eq_zero e.constantCoeff_hom _ e'.constantCoeff_hom,
    PowerSeries.constantCoeff_subst_eq_zero e'.constantCoeff_inv _ e.constantCoeff_inv,
    by rw [← PowerSeries.subst_comp_subst_apply (hs e'.constantCoeff_hom) (hs e.constantCoeff_hom),
      PowerSeries.subst_comp_subst_apply (hs e'.constantCoeff_inv) (hs e'.constantCoeff_hom),
      e'.inv_subst_hom, PowerSeries.X_subst, e.inv_subst_hom],
    by rw [← PowerSeries.subst_comp_subst_apply (hs e.constantCoeff_inv) (hs e'.constantCoeff_inv),
      PowerSeries.subst_comp_subst_apply (hs e.constantCoeff_hom) (hs e.constantCoeff_inv),
      e.hom_subst_inv, PowerSeries.X_subst, e'.hom_subst_inv],
    @comp F G H e.hom e'.hom e.constantCoeff_hom e'.constantCoeff_hom e.map_hom e'.map_hom,
    @comp H G F e'.inv e.inv e'.constantCoeff_inv e.constantCoeff_inv e'.map_inv e.map_inv⟩

/-- An object of `fgl(R)`: a one-dimensional commutative formal group law over `R`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-groupoid-fgl-r-of-formal-group-laws. -/
structure FGL (R : Type*) [CommRing R] where
  /-- The underlying formal group law `F(x, y)`. -/
  toFormalGroup : FormalGroup R
  /-- Commutativity `F(x, y) = F(y, x)`. -/
  [isComm : toFormalGroup.IsComm]

attribute [instance] FGL.isComm

/-- The groupoid `fgl(R)`: objects are the formal group laws over `R`, morphisms `F ⟶ G` are the
isomorphisms `F → G`, composed as power series (`e ≫ e'` has series `e'(e(x))`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-groupoid-fgl-r-of-formal-group-laws. -/
instance FGL.instGroupoid : CategoryTheory.Groupoid (FGL R) where
  Hom F G := Iso F.toFormalGroup G.toFormalGroup
  id F := Iso.refl F.toFormalGroup
  comp e e' := Iso.trans e e'
  id_comp := fun (e : Iso _ _) ↦ Iso.ext (PowerSeries.X_subst e.hom)
    (PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_inv))
  comp_id := fun (e : Iso _ _) ↦ Iso.ext
    (PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_hom))
    (PowerSeries.X_subst e.inv)
  assoc := fun (e : Iso _ _) (e' : Iso _ _) (e'' : Iso _ _) ↦ Iso.ext
    (PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' e'.constantCoeff_hom)
      (PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_hom) e''.hom).symm
    (PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' e'.constantCoeff_inv)
      (PowerSeries.HasSubst.of_constantCoeff_zero' e''.constantCoeff_inv) e.inv)
  inv e := Iso.symm e
  inv_comp := fun (e : Iso _ _) ↦ Iso.ext e.hom_subst_inv e.hom_subst_inv
  comp_inv := fun (e : Iso _ _) ↦ Iso.ext e.inv_subst_hom e.inv_subst_hom

/-- Base change `φ_* : fgl(R) ⥤ fgl(S)` along a ring map `φ : R →+* S`: it applies `φ` to every
coefficient, of a formal group law (`FormalGroup.map`) and of an isomorphism.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.5, (1.5.1).
See more: Hazewinkel, Formal Groups and Applications, §1.5, unnumbered (eqn 1.5.1).
See more: Hazewinkel, Formal Groups and Applications, §9.5, unnumbered.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §2.2, prose.
Catalogue: ht-con-base-change-of-a-formal-group-law. -/
def FGL.baseChange {S : Type*} [CommRing S] (φ : R →+* S) :
    CategoryTheory.Functor (FGL R) (FGL S) :=
  have hm {σ : Type} (p : PowerSeries R) (a : MvPowerSeries σ R) (ha : a.constantCoeff = 0) :
      (p.subst a).map φ = (PowerSeries.map φ p).subst (a.map φ) :=
    PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha) p
  have hcc (p : PowerSeries R) (hp : p.constantCoeff = 0) :
      (PowerSeries.map φ p).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_zero]
  have hinv (p q : PowerSeries R) (hq : q.constantCoeff = 0) (h : p.subst q = PowerSeries.X) :
      (PowerSeries.map φ p).subst (PowerSeries.map φ q) = PowerSeries.X :=
    (hm p q hq).symm.trans (by rw [h]; exact PowerSeries.map_X φ)
  have hmap {A B : FormalGroup R} (p : PowerSeries R) (hp : p.constantCoeff = 0)
      (h : p.subst A.toPowerSeries = B.toPowerSeries.subst
        fun i ↦ p.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) :
      (PowerSeries.map φ p).subst (A.map φ).toPowerSeries = (B.map φ).toPowerSeries.subst
        fun i ↦ (PowerSeries.map φ p).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) S) :=
    (hm p _ A.zero_constantCoeff).symm.trans <| (congrArg (MvPowerSeries.map φ) h).trans <|
      (MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) p hp) _).trans
      (congrArg (MvPowerSeries.subst · _) (funext fun i ↦ (hm p _
        (MvPowerSeries.constantCoeff_X i)).trans
        (congrArg (PowerSeries.subst · _) (MvPowerSeries.map_X φ i))))
  { obj F := { toFormalGroup := F.toFormalGroup.map φ, isComm := ⟨by
      rw [FormalGroup.map_toPowerSeries]
      nth_rw 1 [F.isComm.comm]
      rw [MvPowerSeries.map_subst MvPowerSeries.HasSubst.X_X]
      congr 1
      funext i
      fin_cases i
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta,
          Matrix.cons_val_zero, MvPowerSeries.map_X]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPowerSeries.map_X]⟩ }
    map := fun (e : Iso _ _) ↦ Iso.mk (PowerSeries.map φ e.hom) (PowerSeries.map φ e.inv)
      (hcc _ e.constantCoeff_hom) (hcc _ e.constantCoeff_inv)
      (hinv _ _ e.constantCoeff_hom e.inv_subst_hom) (hinv _ _ e.constantCoeff_inv e.hom_subst_inv)
      (hmap _ e.constantCoeff_hom e.map_hom) (hmap _ e.constantCoeff_inv e.map_inv)
    map_id _ := Iso.ext (PowerSeries.map_X φ) (PowerSeries.map_X φ)
    map_comp := fun (e : Iso _ _) (e' : Iso _ _) ↦ Iso.ext
      (hm e'.hom e.hom e.constantCoeff_hom) (hm e.inv e'.inv e'.constantCoeff_inv) }

/-- Transport of `F` along a coordinate change `f` (`f(0) = 0`, `f'(0)` a unit): the formal
group law `G(x, y) = f(F(f⁻¹(x), f⁻¹(y)))`, together with `f` as an isomorphism `F ⟶ G`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-con-transport-of-a-formal-group-law-along-a-coordinate-change. -/
def FGL.transportWithIso (F : FGL R) (f : PowerSeries R) (hf : f.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 f)) :
    Σ G : FGL R, F ⟶ G :=
  have hlin0 (P : MvPowerSeries (Fin 2) R) : PowerSeries.coeff 1
      (MvPowerSeries.subst ![(PowerSeries.X : PowerSeries R), 0] P) =
        P.coeff (Finsupp.single 0 1) := by
    rw [PowerSeries.coeff, MvPowerSeries.coeff_subst, finsum_eq_single _ (Finsupp.single 0 1)]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        pow_zero, Finsupp.prod_single_index, pow_one, PowerSeries.coeff_coeToMvPowerSeries,
        PowerSeries.coeff_one_X, smul_eq_mul, mul_one]
    · intro d hd
      by_cases hd₁ : d 1 = 0
      · by_cases hd₀ : d 0 = 0
        · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finsupp.prod_pow, Fin.prod_univ_two,
            Fin.isValue, Matrix.cons_val_zero, hd₀, pow_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hd₁, mul_one, PowerSeries.coeff_coeToMvPowerSeries,
            PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_zero]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finsupp.prod_pow, Fin.prod_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd₁,
          pow_zero, mul_one, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow,
          smul_eq_mul, mul_ite, mul_zero, ite_eq_right_iff]
        grind
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finsupp.prod_pow, Fin.prod_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
        hd₁, not_false_eq_true, zero_pow, mul_zero, MvPowerSeries.coeff_zero, smul_eq_mul]
    · exact MvPowerSeries.HasSubst.X_zero
  have hlin1 (P : MvPowerSeries (Fin 2) R) : PowerSeries.coeff 1
      (MvPowerSeries.subst ![0, (PowerSeries.X : PowerSeries R)] P) =
        P.coeff (Finsupp.single 1 1) := by
    rw [PowerSeries.coeff, MvPowerSeries.coeff_subst, finsum_eq_single _ (Finsupp.single 1 1)]
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pow_zero, Finsupp.prod_single_index, pow_one,
        PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_one_X, smul_eq_mul, mul_one]
    · intro d hd
      by_cases hd₁ : d 0 = 0
      · by_cases hd₀ : d 1 = 0
        · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finsupp.prod_pow, Fin.prod_univ_two,
            Fin.isValue, Matrix.cons_val_zero, hd₁, pow_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hd₀, mul_one, PowerSeries.coeff_coeToMvPowerSeries,
            PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_zero]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finsupp.prod_pow, Fin.prod_univ_two,
          Fin.isValue, Matrix.cons_val_zero, hd₁, pow_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_mul, PowerSeries.coeff_coeToMvPowerSeries,
          PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
        grind
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finsupp.prod_pow, Fin.prod_univ_two,
        Fin.isValue, Matrix.cons_val_zero, ne_eq, hd₁, not_false_eq_true, zero_pow,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, MvPowerSeries.coeff_zero,
        smul_eq_mul, mul_zero]
    · exact MvPowerSeries.HasSubst.zero_X
  have hf' := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hg : (f.substInvOfIsUnit hu).constantCoeff = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit f hu
  have hgs {σ : Type} (c : MvPowerSeries σ R) (hc : c.constantCoeff = 0) :
      ((f.substInvOfIsUnit hu).subst c).constantCoeff = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hc _ hg
  have hw := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
    hgs (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) (MvPowerSeries.constantCoeff_X i)
  have hP0 := MvPowerSeries.constantCoeff_subst_eq_zero hw (fun i ↦ hgs _
    (MvPowerSeries.constantCoeff_X i)) F.toFormalGroup.zero_constantCoeff
  let G : MvPowerSeries (Fin 2) R := f.subst (F.toFormalGroup.toPowerSeries.subst fun i ↦
    (f.substInvOfIsUnit hu).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R))
  have hG0 : G.constantCoeff = 0 := PowerSeries.constantCoeff_subst_eq_zero hP0 f hf
  have hs {σ : Type} (c : MvPowerSeries σ R) (hc : c.constantCoeff = 0) :
      PowerSeries.HasSubst ((f.substInvOfIsUnit hu).subst c) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (hgs c hc)
  have key {σ : Type} (a : Fin 2 → MvPowerSeries σ R) (ha : ∀ i, (a i).constantCoeff = 0) :
      MvPowerSeries.subst a G = f.subst (F.toFormalGroup.toPowerSeries.subst fun i ↦
        (f.substInvOfIsUnit hu).subst (a i)) := by
    have ha' := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
    refine (MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ : Unit ↦ hP0) ha' f).trans ?_
    refine congrArg (PowerSeries.subst · f)
      ((MvPowerSeries.subst_comp_subst_apply hw ha' _).trans ?_)
    exact congrArg (MvPowerSeries.subst · _) (funext fun i ↦
      (MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero
        fun _ : Unit ↦ MvPowerSeries.constantCoeff_X i) ha' _).trans
      (congrArg (PowerSeries.subst · _) (MvPowerSeries.subst_X ha' i)))
  have key2 {σ : Type} (a b : MvPowerSeries σ R) (ha : a.constantCoeff = 0)
      (hb : b.constantCoeff = 0) : MvPowerSeries.subst ![a, b] G = f.subst
        (F.toFormalGroup.toPowerSeries.subst
          ![(f.substInvOfIsUnit hu).subst a, (f.substInvOfIsUnit hu).subst b]) :=
    (key ![a, b] fun i ↦ by fin_cases i <;> assumption).trans
      (congrArg (fun v ↦ f.subst (MvPowerSeries.subst v _)) (funext fun i ↦ by fin_cases i <;> rfl))
  have keyInv2 {σ : Type} (a b : MvPowerSeries σ R) (ha : a.constantCoeff = 0)
      (hb : b.constantCoeff = 0) : (f.substInvOfIsUnit hu).subst (MvPowerSeries.subst ![a, b] G) =
        F.toFormalGroup.toPowerSeries.subst
          ![(f.substInvOfIsUnit hu).subst a, (f.substInvOfIsUnit hu).subst b] := by
    have hv : ∀ i, (![(f.substInvOfIsUnit hu).subst a,
        (f.substInvOfIsUnit hu).subst b] i).constantCoeff = 0 := fun i ↦ by
      fin_cases i <;> [exact hgs a ha; exact hgs b hb]
    have hQ := PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hv) hv F.toFormalGroup.zero_constantCoeff)
    rw [key2 a b ha hb, ← PowerSeries.subst_comp_subst_apply hf' hQ,
      PowerSeries.subst_substInvOfIsUnit_left f hf hu, PowerSeries.subst_X hQ]
  have hGc {σ : Type} (a b : MvPowerSeries σ R) (ha : a.constantCoeff = 0)
      (hb : b.constantCoeff = 0) : (MvPowerSeries.subst ![a, b] G).constantCoeff = 0 := by
    have hv : ∀ i, (![a, b] i).constantCoeff = 0 := fun i ↦ by fin_cases i <;> assumption
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hv) hv hG0
  ⟨{ toFormalGroup :=
      { toPowerSeries := G
        zero_constantCoeff := hG0
        lin_coeff_X := by
          have h := key2 (PowerSeries.X : PowerSeries R) 0 PowerSeries.constantCoeff_X (map_zero _)
          rw [PowerSeries.X_subst, PowerSeries.subst_zero_of_constantCoeff_zero hg,
            F.toFormalGroup.add_zero (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
            PowerSeries.subst_substInvOfIsUnit_right f hf hu] at h
          exact (hlin0 G).symm.trans ((congrArg (PowerSeries.coeff 1) h).trans
            PowerSeries.coeff_one_X)
        lin_coeff_Y := by
          have h := key2 0 (PowerSeries.X : PowerSeries R) (map_zero _) PowerSeries.constantCoeff_X
          rw [PowerSeries.X_subst, PowerSeries.subst_zero_of_constantCoeff_zero hg,
            F.toFormalGroup.zero_add (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
            PowerSeries.subst_substInvOfIsUnit_right f hf hu] at h
          exact (hlin1 G).symm.trans ((congrArg (PowerSeries.coeff 1) h).trans
            PowerSeries.coeff_one_X)
        assoc := by
          have gen (a b c : MvPowerSeries (Fin 3) R) (ha : a.constantCoeff = 0)
              (hb : b.constantCoeff = 0) (hc : c.constantCoeff = 0) :
              MvPowerSeries.subst ![MvPowerSeries.subst ![a, b] G, c] G =
                MvPowerSeries.subst ![a, MvPowerSeries.subst ![b, c] G] G := by
            rw [key2 _ c (hGc a b ha hb) hc, keyInv2 a b ha hb,
              F.toFormalGroup.assoc' (hs a ha) (hs b hb) (hs c hc), ← keyInv2 b c hb hc,
              ← key2 a _ ha (hGc b c hb hc)]
          exact gen _ _ _ (MvPowerSeries.constantCoeff_X _) (MvPowerSeries.constantCoeff_X _)
            (MvPowerSeries.constantCoeff_X _) }
     isComm := ⟨by
      have gen (a b : MvPowerSeries (Fin 2) R) (ha : a.constantCoeff = 0)
          (hb : b.constantCoeff = 0) :
          MvPowerSeries.subst ![a, b] G = MvPowerSeries.subst ![b, a] G := by
        rw [key2 a b ha hb, key2 b a hb ha, F.toFormalGroup.comm' (hs a ha) (hs b hb)]
      refine (congrFun MvPowerSeries.subst_self G).symm.trans
        ((congrArg (MvPowerSeries.subst · G) ?_).trans
          (gen _ _ (MvPowerSeries.constantCoeff_X 0) (MvPowerSeries.constantCoeff_X 1)))
      funext i
      fin_cases i <;> rfl⟩ },
    Iso.mk f (f.substInvOfIsUnit hu) hf hg (PowerSeries.subst_substInvOfIsUnit_left f hf hu)
      (PowerSeries.subst_substInvOfIsUnit_right f hf hu)
      (((congrArg (PowerSeries.subst · f) (congrFun MvPowerSeries.subst_self _).symm).trans
        (congrArg (fun v ↦ f.subst (MvPowerSeries.subst v F.toFormalGroup.toPowerSeries))
          (funext fun i ↦ (show (f.substInvOfIsUnit hu).subst
              (f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) = MvPowerSeries.X i by
            rw [← PowerSeries.subst_comp_subst_apply hf' (PowerSeries.HasSubst.X i),
              PowerSeries.subst_substInvOfIsUnit_left f hf hu,
              PowerSeries.subst_X (PowerSeries.HasSubst.X i)]).symm))).trans
        (key _ fun i ↦ PowerSeries.constantCoeff_subst_eq_zero
          (MvPowerSeries.constantCoeff_X i) f hf).symm)
      ((PowerSeries.subst_comp_subst_apply hf' (PowerSeries.HasSubst.of_constantCoeff_zero hP0)
        _).symm.trans (by
          rw [PowerSeries.subst_substInvOfIsUnit_left f hf hu,
            PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hP0)]))⟩

/-- The formal group law obtained by transporting `F` along a coordinate change `f` with
`f(0) = 0` and `f'(0)` a unit.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-con-transport-of-a-formal-group-law-along-a-coordinate-change. -/
def FGL.transport (F : FGL R) (f : PowerSeries R) (hf : f.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 f)) : FGL R :=
  (F.transportWithIso f hf hu).1

/-- The coordinate change `f`, as an isomorphism `F ⟶ F.transport f` in `fgl(R)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-con-transport-of-a-formal-group-law-along-a-coordinate-change. -/
def FGL.transportIso (F : FGL R) (f : PowerSeries R) (hf : f.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 f)) : F ⟶ F.transport f hf hu :=
  (F.transportWithIso f hf hu).2

end FormalGroup
