import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple
import Canon.RepresentationTheory.Categorification.TwoKacMoody.DegenerateAffineHecke
import Canon.Algebra.Homology.DerivedCategory.Complex
import Canon.CategoryTheory.Bicategory.TwoCategory.Basic
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Finiteness

noncomputable section

open CategoryTheory Limits

namespace TwoKacMoody.SlTwo

open Abelian QuiverHecke
open scoped Classical

variable {k : Type*} [Field k]

section Hecke

variable {V : Type*} [Category V] [Preadditive V] [Linear k V] {E : V ⥤ V}

def heckeX (X : E ⟶ E) : (n : ℕ) → Fin n → End (powE E n)
  | 0, a => a.elim0
  | n + 1, a => if h : (a : ℕ) < n then Functor.whiskerRight (heckeX X n ⟨a, h⟩) E
      else Functor.whiskerLeft (powE E n) X

def heckeT (T : E ⋙ E ⟶ E ⋙ E) : (n : ℕ) → Fin (n - 1) → End (powE E n)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | n + 2, i => if h : (i : ℕ) < n then Functor.whiskerRight (heckeT T (n + 1) ⟨i, by omega⟩) E
      else (Functor.whiskerLeft (powE E n) T : powE E n ⋙ E ⋙ E ⟶ powE E n ⋙ E ⋙ E)

def IsAffineHeckeFamily {R : Type*} [Ring R] [Algebra k R] (q : k) {n : ℕ} (x : Fin n → R)
    (t : Fin (n - 1) → R) : Prop :=
  (∀ a, IsUnit (x a)) ∧ (∀ a b, x a * x b = x b * x a) ∧
    (∀ i, (t i + 1) * (t i - algebraMap k R q) = 0) ∧
    (∀ i j : Fin (n - 1), i.1 + 1 < j.1 → t i * t j = t j * t i) ∧
    (∀ i j : Fin (n - 1), j.1 = i.1 + 1 → t i * t j * t i = t j * t i * t j) ∧
    (∀ i, t i * x (lft i) * t i = algebraMap k R q * x (rgt i)) ∧
    ∀ i a, a ≠ lft i → a ≠ rgt i → t i * x a = x a * t i

def IsHeckeAction (c : HeckeType k) (X : E ⟶ E) (T : E ⋙ E ⟶ E ⋙ E) : Prop :=
  match c with
  | .affine q => q ≠ 0 ∧ q ≠ 1 ∧ ∀ n, IsAffineHeckeFamily q (heckeX X n) (heckeT T n)
  | .degenerate => ∀ n, ∃ ρ : DegenerateAffineHecke k n →ₐ[k] End (powE E n),
      (∀ a, ρ (DegenerateAffineHecke.X k a) = heckeX X n a) ∧
        ∀ i, ρ (DegenerateAffineHecke.T k i) = heckeT T n i
  | .nil => ∀ n, ∃ ρ : NilAffineHecke k n →ₐ[k] End (powE E n),
      (∀ a, ρ (NilAffineHecke.dot k n a) = heckeX X n a) ∧
        ∀ i, ρ (NilAffineHecke.cross k n i) = heckeT T n i

end Hecke

def IsLocallyFiniteSlTwo {K : Type*} [AddCommGroup K] (e f : AddMonoid.End K) : Prop :=
  (e * f - f * e) * e - e * (e * f - f * e) = 2 • e ∧
    (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f) ∧
    ∀ v, ∃ W : AddSubgroup K, W.FG ∧ v ∈ W ∧ ∀ w ∈ W, e w ∈ W ∧ f w ∈ W

def IsIntegrableKacMoodyAction {I K : Type*} [AddCommGroup K] (C : Matrix I I ℤ)
    (e f : I → AddMonoid.End K) : Prop :=
  (∀ i j, (e i * f i - f i * e i) * (e j * f j - f j * e j) =
      (e j * f j - f j * e j) * (e i * f i - f i * e i)) ∧
    (∀ i j, (e i * f i - f i * e i) * e j - e j * (e i * f i - f i * e i) = C i j • e j) ∧
    (∀ i j, (e i * f i - f i * e i) * f j - f j * (e i * f i - f i * e i) = -(C i j • f j)) ∧
    (∀ i j, i ≠ j → e i * f j = f j * e i) ∧
    (∀ i j, i ≠ j → (fun y => e i * y - y * e i)^[(1 - C i j).toNat] (e j) = 0 ∧
      (fun y => f i * y - y * f i)^[(1 - C i j).toNat] (f j) = 0) ∧
    ∀ i v, ∃ n : ℕ, (e i ^ n) v = 0 ∧ (f i ^ n) v = 0

def shiftCartan (q : kˣ) (I : Set k) : Matrix I I ℤ := fun i j =>
  if i = j then 2 else
    -((if (j : k) = (if (q : k) = 1 then (i : k) + 1 else q * i) then 1 else 0) +
      (if (i : k) = (if (q : k) = 1 then (j : k) + 1 else q * j) then 1 else 0))

structure WeightData {I : Type*} (C : Matrix I I ℤ) (L : Type*) [AddCommGroup L] where
  simpleRoot : I → L
  simpleCoroot : I → L →+ ℤ
  pairing_simpleCoroot_simpleRoot (i j : I) : simpleCoroot i (simpleRoot j) = C i j

section Decomposition

variable {V : Type*} [Category V] [Preadditive V] [Linear k V]

structure EigenDecomposition (G : V ⥤ V) (Y : G ⟶ G) (I : Set k) where
  part : I → V ⥤ V
  [additive : ∀ i, (part i).Additive]
  [exact : ∀ i, PreservesFiniteLimits (part i)]
  [coexact : ∀ i, PreservesFiniteColimits (part i)]
  incl (i : I) : part i ⟶ G
  proj (i : I) : G ⟶ part i
  incl_proj (i : I) : incl i ≫ proj i = 𝟙 _
  incl_proj_of_ne (i j : I) : i ≠ j → incl i ≫ proj j = 0
  sum_eq (M : V) : ∃ s : Finset I, ∑ i ∈ s, (proj i ≫ incl i).app M = 𝟙 _
  diag (i j : I) : i ≠ j → incl i ≫ Y ≫ proj j = 0
  eigen (i : I) (M : V) :
    IsNilpotent ((show End ((part i).obj M) from (incl i ≫ Y ≫ proj i).app M) -
      algebraMap k (End ((part i).obj M)) (i : k))

attribute [instance] EigenDecomposition.additive EigenDecomposition.exact
  EigenDecomposition.coexact

variable {E : V ⥤ V} {X : E ⟶ E} {I : Set k} (d : EigenDecomposition E X I)

/-- The endomorphism `X` on `E_i`. -/
def EigenDecomposition.res (i : I) : End (d.part i) := d.incl i ≫ X ≫ d.proj i

/-- The dot `x_i` on `E_i`: `X - i` for `q = 1` and `i⁻¹ X - 1` for `q ≠ 1`, so that it is locally
nilpotent. For `q ≠ 1` Rouquier, *2-Kac–Moody algebras*, has `i⁻¹ X` on p. 64 and this normalisation
in Theorem 3.19; differences of dots are the same for both. -/
def EigenDecomposition.x (q : kˣ) (i : I) : End (d.part i) :=
  if (q : k) = 1 then d.res i - algebraMap k _ (i : k) else (i : k)⁻¹ • d.res i - 1

/-- `c · E_a X - X E_b` on `E_a E_b`, with the eigenvalue `c b - a`. -/
def EigenDecomposition.dx (a b : I) (c : k) : End (d.part b ⋙ d.part a) :=
  c • Functor.whiskerRight (d.res b) (d.part a) - Functor.whiskerLeft (d.part b) (d.res a)

/-- The part `E_i E_j ⟶ E_j E_i` of `T`. -/
def EigenDecomposition.tRes (T : E ⋙ E ⟶ E ⋙ E) (i j : I) :
    d.part j ⋙ d.part i ⟶ d.part i ⋙ d.part j :=
  (d.incl j ◫ d.incl i) ≫ T ≫ (d.proj i ◫ d.proj j)

/-- The crossing `τ_ii` on `E_i E_i`. -/
def EigenDecomposition.tauSelf (T : E ⋙ E ⟶ E ⋙ E) (q : kˣ) (i : I) :
    End (d.part i ⋙ d.part i) :=
  if (q : k) = 1 then
    Ring.inverse (d.dx i i 1 + 1) * ((show End (d.part i ⋙ d.part i) from d.tRes T i i) - 1)
  else (i : k) • (Ring.inverse (d.dx i i q) *
    ((show End (d.part i ⋙ d.part i) from d.tRes T i i) - algebraMap k _ (q : k)))

/-- The crossing `τ_ij : E_i E_j ⟶ E_j E_i`. For `i ≠ j` it is the part of `T` between these
functors, followed by a rational function of `X` on `E_j E_i`; the constants in the formulas of
Rouquier, *2-Kac–Moody algebras*, p. 64, only cancel the part of `T` from `E_i E_j` to itself. That
page has the cases without a denominator for `i = j + 1` and `i = q j`. The denominator of the last
formula is nilpotent for `j = i + 1` and `j = q i`, so these are the cases meant; with them the
quadratic relation of §4.1.1 holds. -/
def EigenDecomposition.tau (T : E ⋙ E ⟶ E ⋙ E) (q : kˣ) (i j : I) :
    d.part j ⋙ d.part i ⟶ d.part i ⋙ d.part j :=
  if h : i = j then by subst h; exact d.tauSelf T q i
  else d.tRes T i j ≫ if (q : k) = 1 then
      (if (j : k) = i + 1 then d.dx j i 1 else d.dx j i 1 * Ring.inverse (d.dx j i 1 + 1))
    else if (j : k) = q * i then ((q : k)⁻¹ * (i : k)⁻¹) • d.dx j i 1
    else d.dx j i 1 * Ring.inverse (d.dx j i q)

end Decomposition

section Categorification

variable (k) (V : Type*) [Category V] [Abelian V] [Linear k V]

def IsFiniteLengthLinear : Prop :=
  (∀ M : V, IsArtinianObject M ∧ IsNoetherianObject M) ∧
    ∀ (S : V) [Simple S] (f : S ⟶ S), ∃! c : k, f = c • 𝟙 S

structure CategorificationData where
  E : V ⥤ V
  F : V ⥤ V
  [additiveE : E.Additive] [additiveF : F.Additive] [linearE : E.Linear k] [linearF : F.Linear k]
  [exactE : PreservesFiniteLimits E] [coexactE : PreservesFiniteColimits E]
  [exactF : PreservesFiniteLimits F] [coexactF : PreservesFiniteColimits F]
  adj : E ⊣ F
  X : E ⟶ E
  T : E ⋙ E ⟶ E ⋙ E
  leftAdjoint : Nonempty (F ⊣ E)

attribute [instance] CategorificationData.additiveE CategorificationData.additiveF
  CategorificationData.linearE CategorificationData.linearF
  CategorificationData.exactE CategorificationData.coexactE CategorificationData.exactF
  CategorificationData.coexactF

omit [Linear k V] in
def IsWeightDecomposition {L : Type*} (wt : L → ObjectProperty V) : Prop :=
  (∀ l μ, l ≠ μ → ∀ (M N : V), wt l M → wt μ N → ∀ f : M ⟶ N, f = 0) ∧
    ∀ M : V, ∃ (s : Finset L) (N : s → V), (∀ l : s, wt l (N l)) ∧ Nonempty (M ≅ ∐ N)

end Categorification

section Rickard

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]

structure DividedPowers (P : ℕ → V ⥤ V) (b : ∀ n, End (P n)) where
  obj (n : ℕ) : V ⥤ V
  ι (n : ℕ) : obj n ⟶ P n
  π (n : ℕ) : P n ⟶ obj n
  ι_π (n : ℕ) : ι n ≫ π n = 𝟙 _
  π_ι (n : ℕ) : π n ≫ ι n = b n

variable {E F : V ⥤ V} {bE : ∀ n, End (powE E n)} {bF : ∀ n, End (powF F n)}
  (DE : DividedPowers (powE E) bE) (DF : DividedPowers (powF F) bF) (l : ℤ)

abbrev rickardTerm (n : ℕ) : V ⥤ V := DE.obj ((-l).toNat + n) ⋙ DF.obj (l.toNat + n)

def rickardDiff (adj : E ⊣ F) (n : ℕ) : rickardTerm DE DF l n ⟶ rickardTerm DE DF l (n + 1) :=
  (DE.ι ((-l).toNat + n) ◫ DF.ι (l.toNat + n)) ≫ (show powE E ((-l).toNat + n) ⋙
    powF F (l.toNat + n) ⟶ powE E ((-l).toNat + n + 1) ⋙ powF F (l.toNat + n + 1) from
      Functor.whiskerLeft (powE E ((-l).toNat + n))
        (Functor.whiskerRight adj.unit (powF F (l.toNat + n)))) ≫
    (DE.π ((-l).toNat + n + 1) ◫ DF.π (l.toNat + n + 1))

def rickardComplex (adj : E ⊣ F)
    (hd : ∀ n, rickardDiff DE DF l adj n ≫ rickardDiff DE DF l adj (n + 1) = 0) :
    CochainComplex (V ⥤ V) ℤ :=
  (CochainComplex.of (rickardTerm DE DF l) (rickardDiff DE DF l adj) hd).extend
    (ComplexShape.embeddingUpIntGE ((-l).toNat : ℤ))

variable (Θ : CochainComplex (V ⥤ V) ℤ) [∀ p, (Θ.X p).Additive] (C : CochainComplex V ℤ)

def rickardBicomplex : HomologicalComplex₂ V (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  CochainComplex.of (fun p => ((Θ.X p).mapHomologicalComplex _).obj C)
    (fun p => (NatTrans.mapHomologicalComplex (Θ.d p (p + 1)) _).app C) fun p => by
      ext i
      show (Θ.d p (p + 1)).app (C.X i) ≫ (Θ.d (p + 1) (p + 1 + 1)).app (C.X i) = 0
      rw [← NatTrans.comp_app, HomologicalComplex.d_comp_d, NatTrans.app_zero]

def rickardFunctorObj [(rickardBicomplex Θ C).HasTotal (ComplexShape.up ℤ)] :
    CochainComplex V ℤ :=
  (rickardBicomplex Θ C).total (ComplexShape.up ℤ)

set_option linter.unusedSimpArgs false in
def rickardBicomplexMap {C C' : CochainComplex V ℤ} (f : C ⟶ C') :
    rickardBicomplex Θ C ⟶ rickardBicomplex Θ C' :=
  CochainComplex.ofHom (fun p => ((Θ.X p).mapHomologicalComplex _).map f) fun p => by
    ext q
    simp only [rickardBicomplex, CochainComplex.of_d, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
      NatTrans.naturality, HomologicalComplex.zero_f, comp_zero, zero_comp]

def rickardBicomplexFunctor :
    CochainComplex V ℤ ⥤ HomologicalComplex₂ V (ComplexShape.up ℤ) (ComplexShape.up ℤ) where
  obj C := rickardBicomplex Θ C
  map f := rickardBicomplexMap Θ f
  map_id C := by
    ext p q
    exact (Θ.X p).map_id (C.X q)
  map_comp f g := by
    ext p q
    exact (Θ.X p).map_comp (f.f q) (g.f q)

def rickardDomain : ObjectProperty (CochainComplex V ℤ) :=
  fun C => (rickardBicomplex Θ C).HasTotal (ComplexShape.up ℤ)

def rickardFunctor : (rickardDomain Θ).FullSubcategory ⥤ CochainComplex V ℤ where
  obj C :=
    haveI : (rickardBicomplex Θ C.obj).HasTotal (ComplexShape.up ℤ) := C.property
    (rickardBicomplex Θ C.obj).total (ComplexShape.up ℤ)
  map {C C'} f :=
    haveI : (rickardBicomplex Θ C.obj).HasTotal (ComplexShape.up ℤ) := C.property
    haveI : (rickardBicomplex Θ C'.obj).HasTotal (ComplexShape.up ℤ) := C'.property
    HomologicalComplex₂.total.map (rickardBicomplexMap Θ f.hom) (ComplexShape.up ℤ)
  map_id C := by
    have : (rickardBicomplex Θ C.obj).HasTotal (ComplexShape.up ℤ) := C.property
    have h : rickardBicomplexMap Θ (𝟙 C.obj) = 𝟙 _ := (rickardBicomplexFunctor Θ).map_id C.obj
    exact (congrArg (fun φ => HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) h).trans
      (HomologicalComplex₂.total.map_id _ _)
  map_comp {C C' C''} f g := by
    have : (rickardBicomplex Θ C.obj).HasTotal (ComplexShape.up ℤ) := C.property
    have : (rickardBicomplex Θ C'.obj).HasTotal (ComplexShape.up ℤ) := C'.property
    have : (rickardBicomplex Θ C''.obj).HasTotal (ComplexShape.up ℤ) := C''.property
    have h : rickardBicomplexMap Θ (f.hom ≫ g.hom) =
        rickardBicomplexMap Θ f.hom ≫ rickardBicomplexMap Θ g.hom :=
      (rickardBicomplexFunctor Θ).map_comp f.hom g.hom
    exact (congrArg (fun φ => HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) h).trans
      (HomologicalComplex₂.total.map_comp _ _ _)

end Rickard

end TwoKacMoody.SlTwo
