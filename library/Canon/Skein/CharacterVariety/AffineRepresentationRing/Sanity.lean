import Canon.Skein.CharacterVariety.AffineRepresentationRing
import Canon.CharacterVariety.CharRing
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the affine representation ring of a presented group

The universal matrices over the ring satisfy the relators, and the ring is universal for this:
its algebra maps to a commutative `ℂ`-algebra `B` are the tuples of matrices of `SL₂(B)` that
satisfy the relators, that is, the representations in `SL₂(B)` of the presented group.  Hence
the ring depends only on the group, and it is the universal representation ring
`CharacterVariety.RepRing` of the presented group.  Values: the ring of the presentation
`⟨a | a⟩` of the trivial group is `ℂ`, the ring of `⟨a | a²⟩` has exactly two points, and the
ring of `⟨a, b | a b a⁻¹ b⁻¹⟩` is universal for pairs of commuting matrices.
-/

noncomputable section

namespace Skein.AffineRepresentationRing.Sanity

open scoped MatrixGroups

open Matrix MvPolynomial

/-! ### The ring of `n` generic matrices of determinant one -/

section Tuple

variable {α : Type*} {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The map out of the ring of generic matrices attached to a family `σ` of matrices of
determinant one carries the `a`-th generic matrix to `σ a`. -/
theorem map_lift_matrix (σ : α → SL(2, S)) (a : α) :
    SpecialLinearGroup.map (SL2TupleRing.lift (R := ℂ) σ : SL2TupleRing ℂ α →+* S)
      (SL2TupleRing.matrix a) = σ a :=
  Subtype.ext (Matrix.ext fun i j => by
    change SL2TupleRing.lift σ (SL2TupleRing.mk ℂ α (X (a, i, j))) = _
    exact aeval_X (R := ℂ) (fun x : α × Fin 2 × Fin 2 =>
      (σ x.1 : Matrix (Fin 2) (Fin 2) S) x.2.1 x.2.2) (a, i, j))

/-- Evaluating a word on the images of the generic matrices. -/
theorem map_lift_freeGroupLift (σ : α → SL(2, S)) (r : FreeGroup α) :
    SpecialLinearGroup.map (SL2TupleRing.lift (R := ℂ) σ : SL2TupleRing ℂ α →+* S)
      (FreeGroup.lift SL2TupleRing.matrix r) = FreeGroup.lift σ r := by
  have h : (SpecialLinearGroup.map (SL2TupleRing.lift (R := ℂ) σ : SL2TupleRing ℂ α →+* S)).comp
      (FreeGroup.lift SL2TupleRing.matrix) = FreeGroup.lift σ :=
    FreeGroup.ext_hom _ _ fun a => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of]
      exact map_lift_matrix σ a
  exact DFunLike.congr_fun h r

/-- Two algebra maps out of the ring of generic matrices that agree on the entries of every
generic matrix are equal. -/
theorem tuple_algHom_ext {f g : SL2TupleRing ℂ α →ₐ[ℂ] S}
    (h : ∀ a i j, f ((SL2TupleRing.matrix a : SL(2, SL2TupleRing ℂ α)) i j) =
      g ((SL2TupleRing.matrix a : SL(2, SL2TupleRing ℂ α)) i j)) : f = g := by
  have h1 : f.comp (SL2TupleRing.mk ℂ α) = g.comp (SL2TupleRing.mk ℂ α) :=
    MvPolynomial.algHom_ext fun x => h x.1 x.2.1 x.2.2
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (sl2TupleIdeal ℂ α) x
  exact DFunLike.congr_fun h1 p

end Tuple

/-! ### Universal matrices and the universal property -/

section Universal

variable {n : ℕ} {rels : Set (FreeGroup (Fin n))}

/-- The quotient map from the ring of `n` generic matrices onto the affine representation
ring. -/
def mk (n : ℕ) (rels : Set (FreeGroup (Fin n))) :
    SL2TupleRing ℂ (Fin n) →ₐ[ℂ] AffineRepresentationRing n rels :=
  Ideal.Quotient.mkₐ ℂ (relationIdeal n rels)

/-- The universal matrix of the `i`-th generator: the matrix over the affine representation ring
whose entries are the classes of the four coordinate functions of the `i`-th copy of `SL₂`. -/
def univ (n : ℕ) (rels : Set (FreeGroup (Fin n))) (i : Fin n) :
    SL(2, AffineRepresentationRing n rels) :=
  SpecialLinearGroup.map (mk n rels : SL2TupleRing ℂ (Fin n) →+* AffineRepresentationRing n rels)
    (SL2TupleRing.matrix i)

theorem lift_univ (r : FreeGroup (Fin n)) :
    FreeGroup.lift (univ n rels) r =
      SpecialLinearGroup.map
        (mk n rels : SL2TupleRing ℂ (Fin n) →+* AffineRepresentationRing n rels)
        (FreeGroup.lift SL2TupleRing.matrix r) := by
  have h : FreeGroup.lift (univ n rels) = (SpecialLinearGroup.map
      (mk n rels : SL2TupleRing ℂ (Fin n) →+* AffineRepresentationRing n rels)).comp
        (FreeGroup.lift SL2TupleRing.matrix) :=
    FreeGroup.ext_hom _ _ fun a => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of]
      rfl
  exact DFunLike.congr_fun h r

/-- Property: every relator evaluates to the identity matrix on the universal matrices. -/
theorem lift_univ_eq_one {r : FreeGroup (Fin n)} (hr : r ∈ rels) :
    FreeGroup.lift (univ n rels) r = 1 := by
  rw [lift_univ]
  refine Subtype.ext (Matrix.ext fun s t => ?_)
  have h : (FreeGroup.lift (SL2TupleRing.matrix (R := ℂ)) r : SL(2, SL2TupleRing ℂ (Fin n))) s t -
      (1 : Matrix (Fin 2) (Fin 2) (SL2TupleRing ℂ (Fin n))) s t ∈ relationIdeal n rels :=
    Ideal.subset_span ⟨r, hr, s, t, rfl⟩
  have h2 : mk n rels ((FreeGroup.lift (SL2TupleRing.matrix (R := ℂ)) r :
      SL(2, SL2TupleRing ℂ (Fin n))) s t -
      (1 : Matrix (Fin 2) (Fin 2) (SL2TupleRing ℂ (Fin n))) s t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 h
  rw [map_sub, sub_eq_zero] at h2
  change mk n rels ((FreeGroup.lift (SL2TupleRing.matrix (R := ℂ)) r :
      SL(2, SL2TupleRing ℂ (Fin n))) s t) = (1 : Matrix (Fin 2) (Fin 2) _) s t
  rw [h2, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- The algebra map out of the affine representation ring attached to a tuple `σ` of matrices
of `SL₂(B)` on which the relators evaluate to the identity. -/
def liftHom (σ : Fin n → SL(2, B)) (hσ : ∀ r ∈ rels, FreeGroup.lift σ r = 1) :
    AffineRepresentationRing n rels →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ (relationIdeal n rels) (SL2TupleRing.lift σ) (by
    have hle : relationIdeal n rels ≤ RingHom.ker (SL2TupleRing.lift (R := ℂ) σ).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨r, hr, s, t, rfl⟩
      have h := congrArg (fun A : SL(2, B) => (A : Matrix (Fin 2) (Fin 2) B) s t)
        ((map_lift_freeGroupLift σ r).trans (hσ r hr))
      change SL2TupleRing.lift σ _ = _ at h
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change SL2TupleRing.lift σ _ = 0
      rw [map_sub, h, Matrix.one_apply, SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs
      · rw [map_one, sub_self]
      · rw [map_zero, sub_self]
    exact fun p hp => hle hp)

theorem map_liftHom_univ (σ : Fin n → SL(2, B)) (hσ : ∀ r ∈ rels, FreeGroup.lift σ r = 1)
    (i : Fin n) :
    SpecialLinearGroup.map (liftHom σ hσ : AffineRepresentationRing n rels →+* B)
      (univ n rels i) = σ i :=
  map_lift_matrix σ i

/-- Two algebra maps out of the affine representation ring that agree on the universal matrices
are equal. -/
theorem algHom_ext {f g : AffineRepresentationRing n rels →ₐ[ℂ] B}
    (h : ∀ i, SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B) (univ n rels i) =
      SpecialLinearGroup.map (g : AffineRepresentationRing n rels →+* B) (univ n rels i)) :
    f = g := by
  have h1 : f.comp (mk n rels) = g.comp (mk n rels) :=
    tuple_algHom_ext fun a i j =>
      congrArg (fun A : SL(2, B) => (A : Matrix (Fin 2) (Fin 2) B) i j) (h a)
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal n rels) x
  exact DFunLike.congr_fun h1 p

end Universal

/-! ### The universal property -/

section UniversalProperty

variable {n : ℕ} {rels : Set (FreeGroup (Fin n))} {B : Type*} [CommRing B] [Algebra ℂ B]

/-- Universal property, existence and uniqueness: for every tuple `σ` of matrices of `SL₂(B)`
on which all relators evaluate to the identity, exactly one `ℂ`-algebra map from the affine
representation ring to `B` carries the universal matrix of each generator `aᵢ` to `σ i`. -/
theorem existsUnique_algHom_of_tuple (σ : Fin n → SL(2, B))
    (hσ : ∀ r ∈ rels, FreeGroup.lift σ r = 1) :
    ∃! f : AffineRepresentationRing n rels →ₐ[ℂ] B, ∀ i,
      SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B) (univ n rels i) = σ i :=
  ⟨liftHom σ hσ, map_liftHom_univ σ hσ, fun _ hg =>
    algHom_ext fun i => (hg i).trans (map_liftHom_univ σ hσ i).symm⟩

/-- Universal property, converse: the images of the universal matrices under a `ℂ`-algebra map
from the affine representation ring to `B` form a tuple on which all relators evaluate to the
identity. -/
theorem lift_map_univ_eq_one (f : AffineRepresentationRing n rels →ₐ[ℂ] B)
    {r : FreeGroup (Fin n)} (hr : r ∈ rels) :
    FreeGroup.lift (fun i =>
      SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B) (univ n rels i)) r
        = 1 := by
  have h : FreeGroup.lift (fun i =>
      SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B) (univ n rels i)) =
      (SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B)).comp
        (FreeGroup.lift (univ n rels)) :=
    FreeGroup.ext_hom _ _ fun a => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of]
  rw [h, MonoidHom.comp_apply, lift_univ_eq_one hr, map_one]

/-- The points of the affine representation ring with values in `B` are the representations in
`SL₂(B)` of the group that the presentation defines: a `ℂ`-algebra map `f` corresponds to the
representation sending each generator `aᵢ` to the image under `f` of its universal matrix. -/
def algHomEquivRep (n : ℕ) (rels : Set (FreeGroup (Fin n))) (B : Type*) [CommRing B]
    [Algebra ℂ B] :
    (AffineRepresentationRing n rels →ₐ[ℂ] B) ≃ (PresentedGroup rels →* SL(2, B)) where
  toFun f := PresentedGroup.toGroup (f := fun i =>
    SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B) (univ n rels i))
    fun _ hr => lift_map_univ_eq_one f hr
  invFun ρ := liftHom (fun i => ρ (PresentedGroup.of i)) fun r hr => by
    have h : FreeGroup.lift (fun i => ρ (PresentedGroup.of i)) =
        ρ.comp (PresentedGroup.mk rels) :=
      FreeGroup.ext_hom _ _ fun a => by
        simp only [MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of]
        rfl
    rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
  left_inv f := algHom_ext fun i => by
    rw [map_liftHom_univ]
    exact PresentedGroup.toGroup.of _
  right_inv ρ := PresentedGroup.ext fun i => by
    rw [PresentedGroup.toGroup.of, map_liftHom_univ]

theorem algHomEquivRep_apply_of (f : AffineRepresentationRing n rels →ₐ[ℂ] B) (i : Fin n) :
    algHomEquivRep n rels B f (PresentedGroup.of i) =
      SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B) (univ n rels i) :=
  PresentedGroup.toGroup.of fun _ hr => lift_map_univ_eq_one f hr

/-- Characterisation: the `ℂ`-algebra maps from the affine representation ring to `B`
correspond to the representations of the presented group in `SL₂(B)`, the map `f` going to the
representation whose value at the generator `aᵢ` is the image under `f` of the universal matrix
of `aᵢ`. -/
theorem exists_equiv_presentedGroup_hom (n : ℕ) (rels : Set (FreeGroup (Fin n))) (B : Type*)
    [CommRing B] [Algebra ℂ B] :
    ∃ e : (AffineRepresentationRing n rels →ₐ[ℂ] B) ≃ (PresentedGroup rels →* SL(2, B)),
      ∀ f i, e f (PresentedGroup.of i) =
        SpecialLinearGroup.map (f : AffineRepresentationRing n rels →+* B) (univ n rels i) :=
  ⟨algHomEquivRep n rels B, algHomEquivRep_apply_of⟩

/-- Property: the affine representation ring is generated, as a `ℂ`-algebra, by the entries of
the universal matrices. -/
theorem adjoin_entries_eq_top (n : ℕ) (rels : Set (FreeGroup (Fin n))) :
    Algebra.adjoin ℂ (Set.range fun x : Fin n × Fin 2 × Fin 2 =>
      (univ n rels x.1 : Matrix (Fin 2) (Fin 2) (AffineRepresentationRing n rels)) x.2.1 x.2.2)
      = ⊤ := by
  have h : (Set.range fun x : Fin n × Fin 2 × Fin 2 =>
      (univ n rels x.1 : Matrix (Fin 2) (Fin 2) (AffineRepresentationRing n rels)) x.2.1 x.2.2)
      = ((mk n rels).comp (SL2TupleRing.mk ℂ (Fin n))) '' Set.range MvPolynomial.X := by
    rw [← Set.range_comp]
    rfl
  have hs1 : Function.Surjective (mk n rels) :=
    Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal n rels)
  have hs2 : Function.Surjective (SL2TupleRing.mk ℂ (Fin n)) :=
    Ideal.Quotient.mkₐ_surjective ℂ (sl2TupleIdeal ℂ (Fin n))
  have hs : Function.Surjective ((mk n rels).comp (SL2TupleRing.mk ℂ (Fin n))) := by
    rw [AlgHom.coe_comp]
    exact hs1.comp hs2
  rw [h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
    (AlgHom.range_eq_top _).2 hs]

end UniversalProperty

/-! ### Independence of the presentation, and the other forms of the ring -/

section Invariance

/-- The correspondence between algebra maps and representations is natural in the target
algebra. -/
theorem algHomEquivRep_comp {n : ℕ} {rels : Set (FreeGroup (Fin n))} {B B' : Type*} [CommRing B]
    [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] (f : AffineRepresentationRing n rels →ₐ[ℂ] B)
    (g : B →ₐ[ℂ] B') :
    algHomEquivRep n rels B' (g.comp f) =
      (SpecialLinearGroup.map (g : B →+* B')).comp (algHomEquivRep n rels B f) :=
  PresentedGroup.ext fun i => by
    rw [MonoidHom.comp_apply, algHomEquivRep_apply_of, algHomEquivRep_apply_of]
    rfl

/-- The theorem of Lubotzky and Magid that the ring depends only on the group: two
presentations, with `n` and `m` generators, of isomorphic groups have isomorphic affine
representation rings. -/
theorem nonempty_algEquiv_of_mulEquiv {n m : ℕ} {rels : Set (FreeGroup (Fin n))}
    {rels' : Set (FreeGroup (Fin m))} (e : PresentedGroup rels ≃* PresentedGroup rels') :
    Nonempty (AffineRepresentationRing n rels ≃ₐ[ℂ] AffineRepresentationRing m rels') := by
  set R := AffineRepresentationRing n rels
  set R' := AffineRepresentationRing m rels'
  let u : PresentedGroup rels →* SL(2, R) := algHomEquivRep n rels R (AlgHom.id ℂ R)
  let u' : PresentedGroup rels' →* SL(2, R') := algHomEquivRep m rels' R' (AlgHom.id ℂ R')
  let φ : R →ₐ[ℂ] R' := (algHomEquivRep n rels R').symm (u'.comp e.toMonoidHom)
  let ψ : R' →ₐ[ℂ] R := (algHomEquivRep m rels' R).symm (u.comp e.symm.toMonoidHom)
  have hφ : algHomEquivRep n rels R' φ = u'.comp e.toMonoidHom := Equiv.apply_symm_apply _ _
  have hψ : algHomEquivRep m rels' R ψ = u.comp e.symm.toMonoidHom := Equiv.apply_symm_apply _ _
  have hu : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (f : R →ₐ[ℂ] B),
      algHomEquivRep n rels B f = (SpecialLinearGroup.map (f : R →+* B)).comp u := fun f => by
    have h := algHomEquivRep_comp (AlgHom.id ℂ R) f
    rwa [AlgHom.comp_id] at h
  have hu' : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (f : R' →ₐ[ℂ] B),
      algHomEquivRep m rels' B f = (SpecialLinearGroup.map (f : R' →+* B)).comp u' := fun f => by
    have h := algHomEquivRep_comp (AlgHom.id ℂ R') f
    rwa [AlgHom.comp_id] at h
  have h1 : ψ.comp φ = AlgHom.id ℂ R := by
    refine (algHomEquivRep n rels R).injective ?_
    rw [algHomEquivRep_comp, hφ, ← MonoidHom.comp_assoc, ← hu', hψ]
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulEquiv.symm_apply_apply]
    rfl
  have h2 : φ.comp ψ = AlgHom.id ℂ R' := by
    refine (algHomEquivRep m rels' R').injective ?_
    rw [algHomEquivRep_comp, hψ, ← MonoidHom.comp_assoc, ← hu, hφ]
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulEquiv.apply_symm_apply]
    rfl
  exact ⟨AlgEquiv.ofAlgHom φ ψ h2 h1⟩

/-- The points of the affine representation ring with values in `B` are in bijection with the
representations of the presented group in `SL₂(B)`. -/
theorem nonempty_equiv_presentedGroup_hom (n : ℕ) (rels : Set (FreeGroup (Fin n))) (B : Type*)
    [CommRing B] [Algebra ℂ B] :
    Nonempty ((AffineRepresentationRing n rels →ₐ[ℂ] B) ≃ (PresentedGroup rels →* SL(2, B))) :=
  ⟨algHomEquivRep n rels B⟩

/-- The affine representation ring of a presentation is the universal `SL₂` representation ring
`CharacterVariety.RepRing` of the group that it presents: an isomorphism of `ℂ`-algebras
carries the universal matrix of each generator to the universal matrix of its class. -/
theorem exists_algEquiv_repRing (n : ℕ) (rels : Set (FreeGroup (Fin n))) :
    ∃ e : AffineRepresentationRing n rels ≃ₐ[ℂ] CharacterVariety.RepRing ℂ (PresentedGroup rels),
      ∀ i, (univ n rels i : Matrix (Fin 2) (Fin 2) (AffineRepresentationRing n rels)).map e =
        CharacterVariety.RepRing.univMatrix ℂ (PresentedGroup rels) (PresentedGroup.of i) := by
  set R := AffineRepresentationRing n rels
  set G := PresentedGroup rels
  let u : G →* SL(2, R) := algHomEquivRep n rels R (AlgHom.id ℂ R)
  let φ : R →ₐ[ℂ] CharacterVariety.RepRing ℂ G :=
    (algHomEquivRep n rels _).symm (CharacterVariety.RepRing.univRep ℂ G)
  let ψ : CharacterVariety.RepRing ℂ G →ₐ[ℂ] R := CharacterVariety.RepRing.liftHom u
  have hφ : algHomEquivRep n rels _ φ = CharacterVariety.RepRing.univRep ℂ G :=
    Equiv.apply_symm_apply _ _
  have hφu : (SpecialLinearGroup.map (φ : R →+* CharacterVariety.RepRing ℂ G)).comp u =
      CharacterVariety.RepRing.univRep ℂ G := by
    have h := algHomEquivRep_comp (AlgHom.id ℂ R) φ
    rw [AlgHom.comp_id, hφ] at h
    exact h.symm
  have hψ : ∀ γ, (CharacterVariety.RepRing.univMatrix ℂ G γ).map ψ = (u γ).1 :=
    CharacterVariety.RepRing.map_liftHom_univMatrix u
  have h1 : φ.comp ψ = AlgHom.id ℂ _ := by
    refine CharacterVariety.RepRing.algHom_ext_univMatrix ℂ G fun γ => ?_
    have h3 : (CharacterVariety.RepRing.univMatrix ℂ G γ).map (φ.comp ψ) =
        ((CharacterVariety.RepRing.univMatrix ℂ G γ).map ψ).map φ := by
      ext i j
      rfl
    rw [h3, hψ]
    have h4 := congrArg (fun r : G →* SL(2, CharacterVariety.RepRing ℂ G) => (r γ).1) hφu
    ext i j
    exact congrFun (congrFun h4 i) j
  have h2 : ψ.comp φ = AlgHom.id ℂ R := by
    refine (algHomEquivRep n rels R).injective ?_
    rw [algHomEquivRep_comp, hφ]
    refine MonoidHom.ext fun γ => Subtype.ext ?_
    exact hψ γ
  refine ⟨AlgEquiv.ofAlgHom φ ψ h1 h2, fun i => ?_⟩
  have h4 := congrArg (fun r : G →* SL(2, CharacterVariety.RepRing ℂ G) =>
    (r (PresentedGroup.of i)).1) hφu
  have h5 : u (PresentedGroup.of i) = univ n rels i :=
    (algHomEquivRep_apply_of (AlgHom.id ℂ R) i).trans
      (Subtype.ext (Matrix.ext fun s t => rfl))
  simp only [MonoidHom.comp_apply, h5] at h4
  exact h4

/-- The ideal of the relators is the ideal `Skein.presentationRepIdeal` over `ℂ`. -/
theorem relationIdeal_eq (n : ℕ) (rels : Set (FreeGroup (Fin n))) :
    relationIdeal n rels = presentationRepIdeal ℂ rels :=
  rfl

/-- The affine representation ring is the ring `Skein.AffineRepRing` over `ℂ` for the same
relators: an isomorphism of `ℂ`-algebras commutes with the two quotient maps from the ring of
`n` generic matrices. -/
theorem exists_algEquiv_affineRepRing (n : ℕ) (rels : Set (FreeGroup (Fin n))) :
    ∃ e : AffineRepresentationRing n rels ≃ₐ[ℂ] AffineRepRing ℂ rels,
      ∀ x : SL2TupleRing ℂ (Fin n), e (mk n rels x) = AffineRepRing.mk ℂ rels x :=
  ⟨Ideal.quotientEquivAlgOfEq ℂ (relationIdeal_eq n rels), fun _ => rfl⟩

end Invariance

/-! ### Values -/

section Values

/-- A matrix of `SL₂(ℂ)` whose square is the identity is the identity or its negative. -/
theorem eq_one_or_eq_neg_of_mul_self (A : SL(2, ℂ)) (h : A * A = 1) :
    A = 1 ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have hd := A.2
  rw [Matrix.det_fin_two] at hd
  have hm := congrArg (fun M : SL(2, ℂ) => (M : Matrix (Fin 2) (Fin 2) ℂ)) h
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] at hm
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true]
    at e00 e01 e10
  set a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hs : a * (a + d) = 2 := by linear_combination e00 + hd
  have hne : a + d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    exact two_ne_zero hs.symm
  have hb : b = 0 := by
    have h1 : b * (a + d) = 0 := by linear_combination e01
    exact (mul_eq_zero.1 h1).resolve_right hne
  have hc : c = 0 := by
    have h1 : c * (a + d) = 0 := by linear_combination e10
    exact (mul_eq_zero.1 h1).resolve_right hne
  have haa : a * a = 1 := by linear_combination e00 - c * hb
  have hda : d = a := by
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at haa
      exact zero_ne_one haa
    have h1 : a * (d - a) = 0 := by linear_combination hd - haa + c * hb
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hane)
  have ha : a = 1 ∨ a = -1 := mul_self_eq_one_iff.1 haa
  rcases ha with ha | ha
  · left
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hda.trans ha
  · right
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using hda.trans ha

/-- Value: for the presentation `⟨a | a⟩` of the trivial group the affine representation ring
is `ℂ`. -/
theorem bijective_algebraMap_of_trivial :
    Function.Bijective
      (algebraMap ℂ (AffineRepresentationRing 1 {FreeGroup.of 0})) := by
  have hσ : ∀ r ∈ ({FreeGroup.of 0} : Set (FreeGroup (Fin 1))),
      FreeGroup.lift (fun _ : Fin 1 => (1 : SL(2, ℂ))) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    rw [hr, FreeGroup.lift_apply_of]
  constructor
  · intro x y h
    have h2 := congrArg (liftHom (fun _ : Fin 1 => (1 : SL(2, ℂ))) hσ) h
    simpa using h2
  · intro x
    have hle : Algebra.adjoin ℂ (Set.range fun x : Fin 1 × Fin 2 × Fin 2 =>
        (univ 1 {FreeGroup.of 0} x.1 :
          Matrix (Fin 2) (Fin 2) (AffineRepresentationRing 1 {FreeGroup.of 0})) x.2.1 x.2.2)
        ≤ ⊥ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨i, s, t⟩, rfl⟩
      have h1 : univ 1 {FreeGroup.of 0} i = 1 := by
        have h := lift_univ_eq_one (rels := {FreeGroup.of (0 : Fin 1)}) (Set.mem_singleton _)
        rw [FreeGroup.lift_apply_of] at h
        rw [Subsingleton.elim i 0]
        exact h
      change (univ 1 {FreeGroup.of 0} i :
        Matrix (Fin 2) (Fin 2) (AffineRepresentationRing 1 {FreeGroup.of 0})) s t ∈
          (⊥ : Subalgebra ℂ (AffineRepresentationRing 1 {FreeGroup.of 0}))
      rw [h1, SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    rw [adjoin_entries_eq_top] at hle
    exact Algebra.mem_bot.1 (hle Algebra.mem_top)

/-- Value: for the presentation `⟨a | ⟩` of the infinite cyclic group the affine representation
ring is the ring of functions on `SL₂(ℂ)`, which is not `ℂ`: the upper right entry of the
universal matrix takes the value `0` at the identity matrix and `1` at a unipotent matrix. -/
theorem not_surjective_algebraMap_of_free :
    ¬ Function.Surjective (algebraMap ℂ (AffineRepresentationRing 1 ∅)) := by
  intro hs
  have hσ : ∀ (A : SL(2, ℂ)), ∀ r ∈ (∅ : Set (FreeGroup (Fin 1))),
      FreeGroup.lift (fun _ : Fin 1 => A) r = 1 := fun _ _ hr => absurd hr (Set.notMem_empty _)
  let T : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  obtain ⟨c, hc⟩ := hs ((univ 1 ∅ 0 : Matrix (Fin 2) (Fin 2) (AffineRepresentationRing 1 ∅)) 0 1)
  have h1 := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (map_liftHom_univ (fun _ : Fin 1 => (1 : SL(2, ℂ))) (hσ 1) 0)
  have h2 := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (map_liftHom_univ (fun _ : Fin 1 => T) (hσ T) 0)
  change liftHom (fun _ : Fin 1 => (1 : SL(2, ℂ))) (hσ 1)
    ((univ 1 ∅ 0 : Matrix (Fin 2) (Fin 2) (AffineRepresentationRing 1 ∅)) 0 1) = _ at h1
  change liftHom (fun _ : Fin 1 => T) (hσ T)
    ((univ 1 ∅ 0 : Matrix (Fin 2) (Fin 2) (AffineRepresentationRing 1 ∅)) 0 1) = _ at h2
  rw [← hc, AlgHom.commutes] at h1 h2
  have h3 : (1 : ℂ) = 0 := by
    have e1 : (algebraMap ℂ ℂ) c = 0 := by simpa using h1
    have e2 : (algebraMap ℂ ℂ) c = 1 := by simpa [T] using h2
    rw [← e2, e1]
  exact one_ne_zero h3

/-- Value: for the presentation `⟨a | a²⟩` of the group of order two the affine representation
ring has exactly two points with values in `ℂ`, the generator going to the identity matrix or
to its negative. -/
theorem card_algHom_of_cyclic_two :
    Nat.card (AffineRepresentationRing 1 {FreeGroup.of 0 ^ 2} →ₐ[ℂ] ℂ) = 2 := by
  let N : SL(2, ℂ) := ⟨-1, by simp [Matrix.det_fin_two]⟩
  have hN : N * N = 1 := Subtype.ext (by
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
    rw [neg_mul_neg, one_mul])
  have hσ : ∀ A : SL(2, ℂ), A * A = 1 → ∀ r ∈ ({FreeGroup.of 0 ^ 2} : Set (FreeGroup (Fin 1))),
      FreeGroup.lift (fun _ : Fin 1 => A) r = 1 := by
    intro A hA r hr
    rw [Set.mem_singleton_iff] at hr
    rw [hr, map_pow, FreeGroup.lift_apply_of, pow_two, hA]
  rw [Nat.card_eq_two_iff]
  refine ⟨liftHom (fun _ : Fin 1 => (1 : SL(2, ℂ))) (hσ 1 (one_mul 1)),
    liftHom (fun _ : Fin 1 => N) (hσ N hN), ?_, ?_⟩
  · intro h
    have h1 := map_liftHom_univ (fun _ : Fin 1 => (1 : SL(2, ℂ))) (hσ 1 (one_mul 1)) 0
    have h2 := map_liftHom_univ (fun _ : Fin 1 => N) (hσ N hN) 0
    rw [h, h2] at h1
    have h3 := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h1
    simp [N] at h3
    norm_num at h3
  · refine Set.eq_univ_of_forall fun f => ?_
    set A : SL(2, ℂ) := SpecialLinearGroup.map
      (f : AffineRepresentationRing 1 {FreeGroup.of 0 ^ 2} →+* ℂ) (univ 1 {FreeGroup.of 0 ^ 2} 0)
      with hAdef
    have hA : A * A = 1 := by
      have h := lift_map_univ_eq_one f (Set.mem_singleton (FreeGroup.of (0 : Fin 1) ^ 2))
      rwa [map_pow, FreeGroup.lift_apply_of, pow_two] at h
    rcases eq_one_or_eq_neg_of_mul_self A hA with h | h
    · left
      refine algHom_ext fun i => ?_
      rw [Subsingleton.elim i 0, map_liftHom_univ]
      exact h
    · right
      refine algHom_ext fun i => ?_
      rw [Subsingleton.elim i 0, map_liftHom_univ]
      exact Subtype.ext h

/-- The single relator `a b a⁻¹ b⁻¹` on two generators `a`, `b`: it presents the free abelian
group of rank two, the fundamental group of the torus. -/
def commutatorRels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹}

/-- Example: for the presentation `⟨a, b | a b a⁻¹ b⁻¹⟩` of the free abelian group of rank
two, the universal matrices of the two generators commute. -/
theorem commute_univ_of_commutatorRels :
    Commute (univ 2 commutatorRels 0) (univ 2 commutatorRels 1) := by
  have h := lift_univ_eq_one (rels := commutatorRels) (Set.mem_singleton _)
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at h
  refine (commute_iff_eq _ _).2 ?_
  have h2 := congrArg (fun x => x * univ 2 commutatorRels 1 * univ 2 commutatorRels 0) h
  simpa [mul_assoc] using h2

/-- Example: the affine representation ring of `⟨a, b | a b a⁻¹ b⁻¹⟩` is universal for pairs
of commuting matrices: for commuting `A₀`, `A₁` in `SL₂(B)` exactly one `ℂ`-algebra map to `B`
carries the universal matrices of the two generators to `A₀` and `A₁`. -/
theorem existsUnique_algHom_of_commute {B : Type*} [CommRing B] [Algebra ℂ B] (A₀ A₁ : SL(2, B))
    (h : Commute A₀ A₁) :
    ∃! f : AffineRepresentationRing 2 commutatorRels →ₐ[ℂ] B,
      SpecialLinearGroup.map (f : AffineRepresentationRing 2 commutatorRels →+* B)
          (univ 2 commutatorRels 0) = A₀ ∧
        SpecialLinearGroup.map (f : AffineRepresentationRing 2 commutatorRels →+* B)
          (univ 2 commutatorRels 1) = A₁ := by
  have hσ : ∀ r ∈ commutatorRels, FreeGroup.lift ![A₀, A₁] r = 1 := by
    intro r hr
    rw [commutatorRels, Set.mem_singleton_iff] at hr
    rw [hr]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]
  refine ⟨liftHom ![A₀, A₁] hσ, ⟨map_liftHom_univ _ hσ 0, map_liftHom_univ _ hσ 1⟩, ?_⟩
  rintro g ⟨h0, h1⟩
  refine algHom_ext fun i => ?_
  fin_cases i
  · exact h0.trans (map_liftHom_univ _ hσ 0).symm
  · exact h1.trans (map_liftHom_univ _ hσ 1).symm

end Values

end Skein.AffineRepresentationRing.Sanity

end
