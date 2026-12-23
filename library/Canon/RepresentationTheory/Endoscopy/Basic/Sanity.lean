import Canon.Lemmas.ComplementaryLemmas.Endoscopy.CentralPoint
import Canon.Lemmas.ComplementaryLemmas.Endoscopy.ConnectedPoints
import Canon.Lemmas.ComplementaryLemmas.Endoscopy.Witnesses.UnitaryTwo
import Canon.RepresentationTheory.Endoscopy.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Endoscopy.Sanity

noncomputable section

open HopfAlgebra ComplementaryLemmas ReductivePinningSanity ReductivePinningSanity.GL2
open scoped TensorProduct

universe u v w

/-- The image in `G(ℂ)` of the points of a reductive group `H` is connected. -/
theorem identityComponent_range {A B ι X Y : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B]
    [HopfAlgebra ℂ B] [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (H : SplitReductiveGroup ℂ B ι X Y) (φ : A →ₐc[ℂ] B) :
    identityComponent (Set.range (complexPointsMap φ)) = Set.range (complexPointsMap φ) := by
  let _ := LanglandsDual.pointsTopology ℂ A
  let _ := LanglandsDual.pointsTopology ℂ B
  refine IsPreconnected.connectedComponentIn ?_ ⟨1, map_one _⟩
  have h : IsPreconnected (Set.univ : Set (Points ℂ B ℂ)) := by
    rw [← connectedComponent_one_eq_univ H]
    exact isPreconnected_connectedComponent
  rw [← Set.image_univ]
  exact h.image _ (continuous_points fun a => continuous_apply_points (φ a)).continuousOn

section Triple

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ι X Y : Type} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] {P : RootDatum ι X Y} {μ : Γ →* P.Aut}
  {G : RootPairing.LGroupDatum P μ} {V : Type w} {D : V → Subgroup Γ}

/-- The element `s` of an endoscopic triple is semisimple.
Catalogue: nt-def-endoscopic-triple. -/
theorem isSemisimplePoint_s (T : EndoscopicTriple G D) : LanglandsDual.IsSemisimplePoint T.s :=
  CentralPoint.isSemisimplePoint_of_mem_center T.H.dualGroup T.s_mem_center

/-- The subgroup `η(Ĥ)` of `Ĝ` is the connected centraliser of a semisimple element, namely `η(s)`.
Catalogue: nt-def-endoscopic-triple. -/
theorem exists_isSemisimplePoint (T : EndoscopicTriple G D) :
    ∃ g : Points ℂ G.Hopf ℂ, LanglandsDual.IsSemisimplePoint g ∧
      (T.image : Set (Points ℂ G.Hopf ℂ)) = identityComponent (Subgroup.centralizer {g}) := by
  obtain ⟨t, ht⟩ := CentralPoint.exists_torusPoint_eq_of_mem_center T.H.dualGroup T.s_mem_center
  refine ⟨T.ηHom T.s, ?_, T.range_eq⟩
  rw [← ht]
  exact CentralPoint.isSemisimplePoint_torusPoint (T.H.dualGroup.torus.comp T.η) t

/-- The embedding `η` is injective on complex points. -/
theorem ηHom_injective (T : EndoscopicTriple G D) : Function.Injective T.ηHom := fun p q h =>
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y => by
    obtain ⟨x, rfl⟩ := T.surjective_η y
    exact congrArg (fun g : Points ℂ G.Hopf ℂ => g.val.ofConv x) h))

/-- The unit of `Ĝ` gives the identity automorphism. -/
theorem one_mem_autSet (T : EndoscopicTriple G D) : 1 ∈ T.autSet :=
  ⟨MulEquiv.refl _, fun σ => ⟨1, fun h => by simp only [MulEquiv.refl_apply, one_mul, inv_one,
    mul_one]⟩, fun h => by simp only [MulEquiv.refl_apply, one_mul, inv_one, mul_one],
    by rw [MulEquiv.refl_apply, mul_inv_cancel]; exact one_mem _⟩

theorem complexPointsMap_id (g : Points ℂ G.Hopf ℂ) :
    complexPointsMap (BialgHom.id ℂ G.Hopf) g = g := Units.ext rfl

/-- `Ĝ` is its own identity component. -/
theorem identityComponent_univ (G : RootPairing.LGroupDatum P μ) :
    identityComponent (Set.univ : Set (Points ℂ G.Hopf ℂ)) = Set.univ := by
  let _ := LanglandsDual.pointsTopology ℂ G.Hopf
  rw [identityComponent, connectedComponentIn_univ, connectedComponent_one_eq_univ G.dualGroup]

/-- The principal triple `(G*, 1, id)`, where `G*` is the quasi-split inner form of `G`. -/
def principalTriple (G : RootPairing.LGroupDatum P μ) (D : V → Subgroup Γ) :
    EndoscopicTriple G D where
  Roots := ι
  Characters := X
  Cocharacters := Y
  rootDatum := P
  galois := μ
  H := G
  s := 1
  s_mem_center := one_mem _
  η := BialgHom.id ℂ _
  surjective_η x := ⟨x, rfl⟩
  range_eq := by
    have h1 : Set.range (complexPointsMap (BialgHom.id ℂ G.Hopf)) = Set.univ :=
      Set.eq_univ_of_forall fun g => ⟨g, complexPointsMap_id g⟩
    have h2 : (Subgroup.centralizer {complexPointsMap (BialgHom.id ℂ G.Hopf) 1} :
        Set (Points ℂ G.Hopf ℂ)) = Set.univ := Set.eq_univ_of_forall fun g => by
      rw [map_one, SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, one_mul, mul_one]
    rw [h1, h2, identityComponent_univ]
  conj_stable σ := ⟨1, fun g => by
    rw [complexPointsMap_id, complexPointsMap_id, one_mul, inv_one, mul_one]⟩
  s_mod_center σ := by
    rw [map_one, inv_one, mul_one, map_one]
    exact one_mem _
  s_locallyTrivial _ := ⟨1, one_mem _, fun σ _ => by
    simp only [map_one, inv_one, mul_one]⟩

/-- An identity component is a subset. -/
theorem identityComponent_subset {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    (S : Set (Points ℂ A ℂ)) : identityComponent S ⊆ S :=
  @connectedComponentIn_subset _ (LanglandsDual.pointsTopology ℂ A) S 1

/-- The principal triple is elliptic.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
theorem isElliptic_principalTriple (G : RootPairing.LGroupDatum P μ) (D : V → Subgroup Γ) :
    (principalTriple G D).IsElliptic := by
  rintro _ ⟨g, hg, rfl⟩
  exact (complexPointsMap_id g).symm ▸ (identityComponent_subset _ hg).1

/-- If `η(s)` is central in `Ĝ`, then `η` maps onto `Ĝ`: the endoscopic group is `G*`.
Catalogue: nt-def-endoscopic-triple. -/
theorem range_eq_univ_of_mem_center (T : EndoscopicTriple G D)
    (h : T.ηHom T.s ∈ Subgroup.center (Points ℂ G.Hopf ℂ)) : Set.range T.ηHom = Set.univ := by
  refine T.range_eq.trans ?_
  rw [show (Subgroup.centralizer {complexPointsMap T.η T.s} : Set (Points ℂ G.Hopf ℂ)) = Set.univ
    from Set.eq_univ_of_forall fun g => Subgroup.mem_centralizer_singleton_iff.2
      (Subgroup.mem_center_iff.1 h g), identityComponent_univ]

/-- For a torus `G` there is exactly one elliptic endoscopic triple up to isomorphism, `(G, 1, id)`.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
theorem ellipticClasses_torus (hG : ∀ g h : Points ℂ G.Hopf ℂ, g * h = h * g)
    (x : EllipticEndoscopicClasses G D) :
    x = Quot.mk _ ⟨principalTriple G D, isElliptic_principalTriple G D⟩ := by
  have hc : ∀ g : Points ℂ G.Hopf ℂ, g ∈ Subgroup.center (Points ℂ G.Hopf ℂ) := fun g =>
    Subgroup.mem_center_iff.2 fun h => hG h g
  induction x using Quot.ind with | _ T
  obtain ⟨T, hT⟩ := T
  refine Quot.sound ⟨MulEquiv.ofBijective T.ηHom ⟨ηHom_injective T, Set.range_eq_univ.1
    (range_eq_univ_of_mem_center T (hc _))⟩, 1, fun σ => ⟨1, fun h => ?_⟩, fun h => ?_, hc _⟩
  · obtain ⟨g, hg⟩ := T.conj_stable σ
    rw [one_mul, inv_one, mul_one]
    exact ((hg h).trans (by rw [hG g, mul_inv_cancel_right]; rfl)).symm
  · rw [one_mul, inv_one, mul_one]
    exact complexPointsMap_id _

/-- If `η` maps onto `Ĝ`, as for the principal triple, then `Out` is trivial and
`ι(G, H) = τ(G) τ(H)⁻¹`.
Catalogue: nt-def-kottwitz-s-constant-g-h. -/
theorem kottwitzConstant_of_range_eq_top (T : EndoscopicTriple G D) (hT : T.image = ⊤)
    (τG τH : ℝ) : Nat.card T.Out = 1 ∧ T.kottwitzConstant τG τH = τG * τH⁻¹ := by
  have hout : T.Out = {(QuotientGroup.mk 1 : Points ℂ G.Hopf ℂ ⧸ T.image)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, one_mem_autSet T, rfl⟩, ?_⟩
    rintro _ ⟨g, -, rfl⟩
    rw [QuotientGroup.eq, hT]
    exact Subgroup.mem_top _
  have hcard : Nat.card T.Out = 1 := by rw [hout, Nat.card_unique]
  refine ⟨hcard, ?_⟩
  rw [EndoscopicTriple.kottwitzConstant, hcard, Nat.cast_one, inv_one, mul_one]

end Triple

section UnitaryTwo

/-- The entry `g i j` of a point `g` of `GL₂`. -/
abbrev entry (g : Points ℂ (GL2 ℂ) ℂ) (i j : Fin 2) : ℂ := g.val.ofConv (x i j)

theorem entry_mul (g h : Points ℂ (GL2 ℂ) ℂ) (i j : Fin 2) :
    entry (g * h) i j = entry g i 0 * entry h 0 j + entry g i 1 * entry h 1 j := by
  rw [entry, mul_val, Fin.sum_univ_two]

/-- The character `χ ↦ a^χ(1, 0) b^χ(0, 1)` of `X^*(T)`. -/
def pairCharacter (a b : ℂˣ) : Multiplicative XG →* ℂˣ where
  toFun χ := a ^ (Multiplicative.toAdd χ (1, 0)) * b ^ (Multiplicative.toAdd χ (0, 1))
  map_one' := by simp
  map_mul' χ ψ := by
    simp only [toAdd_mul, LinearMap.add_apply, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

/-- The point `(a, b)` of the torus `(ℂˣ)²` of `GL₂`. -/
def torusPair (a b : ℂˣ) : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ :=
  torusPoint (torusSplit.torus : AddMonoidAlgebra ℂ XG →ₐ[ℂ] AddMonoidAlgebra ℂ XG)
    ((Units.coeHom ℂ).comp (pairCharacter a b))

theorem torusPair_apply (a b : ℂˣ) (χ : XG) :
    (torusPair a b).val.ofConv (AddMonoidAlgebra.single χ 1) =
      ((a ^ (χ (1, 0)) * b ^ (χ (0, 1)) : ℂˣ) : ℂ) := by
  change AddMonoidAlgebra.lift ℂ ℂ XG _ (AddMonoidAlgebra.single χ 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem torus_ext {p q : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ}
    (h : ∀ χ, p.val.ofConv (AddMonoidAlgebra.single χ 1) =
      q.val.ofConv (AddMonoidAlgebra.single χ 1)) : p = q :=
  Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext h (Subsingleton.elim _ _)))

/-- Every point of the torus is a pair. -/
theorem exists_torusPair (p : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ) : ∃ a b, torusPair a b = p := by
  let t : Multiplicative XG →* ℂˣ :=
    (((p.val.ofConv : AddMonoidAlgebra ℂ XG →* ℂ)).comp (AddMonoidAlgebra.of ℂ XG)).toHomUnits
  refine ⟨t (Multiplicative.ofAdd e₁), t (Multiplicative.ofAdd e₂), torus_ext fun χ => ?_⟩
  have hχ : t (Multiplicative.ofAdd χ) = t (Multiplicative.ofAdd e₁) ^ χ (1, 0) *
      t (Multiplicative.ofAdd e₂) ^ χ (0, 1) := by
    rw [← map_zpow t, ← map_zpow t, ← map_mul t, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    congr 2
    ext <;> simp
  rw [torusPair_apply, ← hχ]
  rfl

theorem torusPair_mul (a b a' b' : ℂˣ) :
    torusPair a b * torusPair a' b' = torusPair (a * a') (b * b') := by
  rw [torusPair, torusPair, ← torusPoint_mul, torusPair]
  refine congrArg _ (MonoidHom.ext fun χ => ?_)
  simp only [pairCharacter, MonoidHom.mul_apply, MonoidHom.coe_comp, Function.comp_apply,
    Units.coeHom_apply, MonoidHom.coe_mk, OneHom.coe_mk, ← Units.val_mul, mul_zpow]
  exact congrArg _ (mul_mul_mul_comm _ _ _ _)

theorem entry_torusPair (a b : ℂˣ) (i j : Fin 2) :
    entry (complexPointsMap (torusGL2 ℂ) (torusPair a b)) i j =
      ![![(a : ℂ), 0], ![0, (b : ℂ)]] i j := by
  change (torusPair a b).val.ofConv (torusAlgHom ℂ (x i j)) = _
  rw [torusAlgHom_x]
  fin_cases i <;> fin_cases j <;> simp [torusPair_apply]

theorem complexPointsAction_apply {Γ : Type} [Group Γ] {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    (a : Γ →* CategoryTheory.Aut (convPointsFunctor ℂ A)) (σ : Γ) (g : Points ℂ A ℂ) :
    complexPointsAction a σ g = ((a σ).hom.app (.of ℂ ℂ)).hom g := rfl

variable {Γ : Type} [Group Γ] {ε : Γ →* ℤˣ} {σ : Γ}

/-- An element of the Galois group that acts trivially on `E` acts trivially on `Ĝ = GL₂`. -/
theorem act_unitaryTwo_one (h : ε σ = 1) (g : Points ℂ (GL2 ℂ) ℂ) :
    complexPointsAction (unitaryTwoAction ε) σ g = g := by
  rw [complexPointsAction_apply, unitaryTwoAction_of_eq_one h]
  rfl

/-- The other elements act by `g ↦ g / det g`. -/
theorem act_unitaryTwo_neg (h : ε σ = -1) (g : Points ℂ (GL2 ℂ) ℂ) (i j : Fin 2) :
    entry (complexPointsAction (unitaryTwoAction ε) σ g) i j *
      (entry g 0 0 * entry g 1 1 - entry g 0 1 * entry g 1 0) = entry g i j := by
  rw [complexPointsAction_apply, unitaryTwoAction_of_eq_neg_one h]
  change g.val.ofConv (DualityInvolutionSanity.cAlg (x i j)) * _ = _
  have hd := congrArg g.val.ofConv (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one] at hd
  rw [DualityInvolutionSanity.cAlg_x]
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination (entry g _ _) * hd

/-- An element of the Galois group that acts trivially on `E` acts trivially on the torus. -/
theorem act_unitaryOneSq_one (h : ε σ = 1) (g : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ) :
    complexPointsAction (unitaryOneSqAction ε) σ g = g := by
  rw [complexPointsAction_apply, unitaryOneSqAction_of_eq_one h]
  rfl

/-- The other elements act on the torus by `t ↦ t⁻¹`. -/
theorem act_unitaryOneSq_neg (h : ε σ = -1) (a b : ℂˣ) :
    complexPointsAction (unitaryOneSqAction ε) σ (torusPair a b) = torusPair a⁻¹ b⁻¹ := by
  rw [complexPointsAction_apply, unitaryOneSqAction_of_eq_neg_one h]
  refine torus_ext fun χ => ?_
  change (torusPair a b).val.ofConv (negCharacters (AddMonoidAlgebra.single χ 1)) = _
  rw [negCharacters, AddMonoidAlgebra.mapDomainBialgHom_single, torusPair_apply, torusPair_apply]
  simp

/-- A diagonal point of `GL₂` is a point of the torus. -/
theorem mem_range_of_diagonal {g : Points ℂ (GL2 ℂ) ℂ} (h01 : entry g 0 1 = 0)
    (h10 : entry g 1 0 = 0) : g ∈ Set.range (complexPointsMap (torusGL2 ℂ)) := by
  have hd := congrArg g.val.ofConv (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one] at hd
  have h0 : entry g 0 0 ≠ 0 ∧ entry g 1 1 ≠ 0 := by
    constructor <;> intro h <;> simp_all
  refine ⟨torusPair (Units.mk0 _ h0.1) (Units.mk0 _ h0.2), point_ext fun i j => ?_⟩
  refine (entry_torusPair _ _ i j).trans ?_
  fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- The points of `GL₂` that commute with `diag(1, c)`, `c ≠ 1`, are those of the torus. -/
theorem centralizer_torusPair {c : ℂˣ} (hc : c ≠ 1) :
    (Subgroup.centralizer {complexPointsMap (torusGL2 ℂ) (torusPair 1 c)} : Set _) =
      Set.range (complexPointsMap (torusGL2 ℂ)) := by
  have hc' : (c : ℂ) - 1 ≠ 0 := fun h => hc (Units.ext (by simpa [sub_eq_zero] using h))
  refine Set.ext fun g => ⟨fun hg => ?_, ?_⟩
  · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hg
    have h01 := congrArg (fun p => entry p 0 1) hg
    have h10 := congrArg (fun p => entry p 1 0) hg
    simp only [entry_mul, entry_torusPair] at h01 h10
    simp at h01 h10
    exact mem_range_of_diagonal
      ((mul_eq_zero.1 (by linear_combination h01 : entry g 0 1 * ((c : ℂ) - 1) = 0)).resolve_right
        hc')
      ((mul_eq_zero.1 (by linear_combination -h10 : entry g 1 0 * ((c : ℂ) - 1) = 0)).resolve_right
        hc')
  · rintro ⟨p, rfl⟩
    obtain ⟨a, b, rfl⟩ := exists_torusPair p
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul,
      torusPair_mul, torusPair_mul, mul_comm a, mul_comm b]

/-- The matrix `[[0, 1], [1, 0]]`. -/
def swapPoint : Points ℂ (GL2 ℂ) ℂ :=
  Points.ofAlgHom ℂ (GL2 ℂ) (liftGL2 ![![0, 1], ![1, 0]] (by simp))

theorem entry_swapPoint (i j : Fin 2) : entry swapPoint i j = ![![(0 : ℂ), 1], ![1, 0]] i j := by
  exact liftGL2_x (k := ℂ) ![![0, 1], ![1, 0]] (by simp) i j

/-- `[[0, 1], [1, 0]]` exchanges the entries of a diagonal matrix. -/
theorem swapPoint_conj (a b : ℂˣ) :
    swapPoint * complexPointsMap (torusGL2 ℂ) (torusPair a b) * swapPoint⁻¹ =
      complexPointsMap (torusGL2 ℂ) (torusPair b a) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun i j => ?_
  refine (entry_mul _ _ i j).trans (Eq.trans ?_ (entry_mul _ _ i j).symm)
  simp only [entry_swapPoint, entry_torusPair]
  fin_cases i <;> fin_cases j <;> simp

/-- On the torus the other elements of the Galois group act by `diag(a, b) ↦ diag(b⁻¹, a⁻¹)`. -/
theorem act_unitaryTwo_torus (h : ε σ = -1) (a b : ℂˣ) :
    complexPointsAction (unitaryTwoAction ε) σ (complexPointsMap (torusGL2 ℂ) (torusPair a b)) =
      complexPointsMap (torusGL2 ℂ) (torusPair b⁻¹ a⁻¹) := by
  refine point_ext fun i j => ?_
  have key := act_unitaryTwo_neg h (complexPointsMap (torusGL2 ℂ) (torusPair a b)) i j
  simp only [entry_torusPair] at key
  refine Eq.trans ?_ (entry_torusPair _ _ i j).symm
  have hab : (a : ℂ) * b ≠ 0 := mul_ne_zero a.ne_zero b.ne_zero
  refine mul_right_cancel₀ hab (Eq.trans ?_ (key.trans ?_))
  · simp
  · have hb : (b : ℂ)⁻¹ * (a * b) = a := by rw [mul_comm, mul_inv_cancel_right₀ b.ne_zero]
    fin_cases i <;> fin_cases j <;> simp [hb]

/-- The element `(1, c)` is fixed by the Galois group if `c² = 1` or `E = F`. -/
theorem act_torusPair_one {c : ℂˣ} (h : ∀ σ, ε σ = -1 → c * c = 1) :
    complexPointsAction (unitaryOneSqAction ε) σ (torusPair 1 c) = torusPair 1 c := by
  rcases Int.units_eq_one_or (ε σ) with hσ | hσ
  · exact act_unitaryOneSq_one hσ _
  · rw [act_unitaryOneSq_neg hσ, inv_one, inv_eq_of_mul_eq_one_left (h σ hσ)]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] (ε) (hε : IsOpen (ε.ker : Set Γ))

/-- For a quadratic extension `E/F` with character `ε`: the group `U(1) × U(1)`, the element
`s = (1, c)` of `(ℂˣ)²` and the diagonal embedding into `GL₂(ℂ)` form an endoscopic triple for
`U(2)`; here `c = -1`, or `ε = 1`, which gives the split torus of `GL₂`.
Catalogue: nt-def-endoscopic-triple. -/
def unitaryTriple (c : ℂˣ) (hc : c ≠ 1) (h : ∀ σ, ε σ = -1 → c * c = 1) {V : Type w}
    (D : V → Subgroup Γ) : EndoscopicTriple (unitaryTwo ε hε) D where
  Roots := Empty
  Characters := ℤ × ℤ
  Cocharacters := XG
  rootDatum := torusDatum.flip
  galois := (signHom negAut negAut_mul_self).comp ε
  H := unitaryOneSq ε hε
  s := torusPair 1 c
  s_mem_center := Subgroup.mem_center_iff.2 fun p => by
    obtain ⟨a, b, rfl⟩ := exists_torusPair p
    rw [torusPair_mul, torusPair_mul, mul_comm a, mul_comm b]
  η := torusGL2 ℂ
  surjective_η := gl2Split.torus_surjective
  range_eq := by
    rw [centralizer_torusPair hc, identityComponent_range torusSplit]
  conj_stable σ := by
    rcases Int.units_eq_one_or (ε σ) with hσ | hσ
    · refine ⟨1, fun p => ?_⟩
      rw [one_mul, inv_one, mul_one]
      exact (act_unitaryTwo_one hσ _).trans (congrArg _ (act_unitaryOneSq_one hσ p).symm)
    · refine ⟨swapPoint, fun p => ?_⟩
      obtain ⟨a, b, rfl⟩ := exists_torusPair p
      rw [act_unitaryOneSq_neg hσ, swapPoint_conj]
      exact act_unitaryTwo_torus hσ a b
  s_mod_center σ := by
    rw [act_torusPair_one h, mul_inv_cancel, map_one]
    exact one_mem _
  s_locallyTrivial _ := ⟨1, one_mem _, fun σ _ => by
    rw [act_torusPair_one h, mul_inv_cancel, map_one, map_one, inv_one, mul_one]⟩

/-- `U(1) × U(1)` is an elliptic endoscopic group of `U(2)`: the elements of `Z(Ĥ) = (ℂˣ)²` that the
Galois group fixes are the four pairs of signs.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
theorem isElliptic_unitaryTriple {c : ℂˣ} (hc : c ≠ 1) (h : ∀ σ, ε σ = -1 → c * c = 1) {V : Type w}
    (D : V → Subgroup Γ) (hσ : ε σ = -1) : (unitaryTriple ε hε c hc h D).IsElliptic := by
  rintro _ ⟨p, hp, rfl⟩
  suffices hp1 : p = 1 by
    rw [hp1, map_one]
    exact one_mem _
  let _ := LanglandsDual.pointsTopology ℂ (AddMonoidAlgebra ℂ XG)
  have h1 : (1 : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ) ∈ connectedComponentIn {p |
      p ∈ Subgroup.center _ ∧ ∀ σ, complexPointsAction (unitaryOneSqAction ε) σ p = p} 1 :=
    mem_connectedComponentIn ⟨one_mem _, fun σ => map_one _⟩
  refine torus_ext fun χ => ?_
  have key := (isPreconnected_connectedComponentIn (x := (1 : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ))
    (F := {p | p ∈ Subgroup.center _ ∧
      ∀ σ, complexPointsAction (unitaryOneSqAction ε) σ p = p})).eq_one_or_eq_neg_one_of_sq_eq
    (f := fun p => p.toAlgHom (AddMonoidAlgebra.single χ 1))
    (continuous_apply_points _).continuousOn fun q hq => by
      have hfix := (connectedComponentIn_subset _ _ hq).2 σ
      obtain ⟨a, b, rfl⟩ := exists_torusPair q
      rw [act_unitaryOneSq_neg hσ] at hfix
      have hv := congrArg (fun p => p.val.ofConv (AddMonoidAlgebra.single χ 1)) hfix
      simp only [torusPair_apply, inv_zpow, ← mul_inv] at hv
      change (torusPair a b).val.ofConv (AddMonoidAlgebra.single χ 1) ^ 2 = 1
      rw [torusPair_apply, sq]
      nth_rewrite 1 [← hv]
      exact Units.inv_mul _
  have e1 : (1 : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ).toAlgHom
      (AddMonoidAlgebra.single χ 1) = 1 := by
    rw [Points.toAlgHom_one_apply]
    simp
  rcases key with key | key
  · exact (key hp).trans e1.symm
  · have := (key h1).symm.trans e1
    norm_num at this

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- `diag(1, c)` is not central in `GL₂` if `c ≠ 1`. -/
theorem torusPair_notMem_center {c : ℂˣ} (hc : c ≠ 1) :
    complexPointsMap (torusGL2 ℂ) (torusPair 1 c) ∉ Subgroup.center (Points ℂ (GL2 ℂ) ℂ) := by
  intro h
  have h1 := congrArg (fun p => entry p 0 1) (Subgroup.mem_center_iff.1 h swapPoint)
  simp only [entry_mul, entry_torusPair, entry_swapPoint] at h1
  exact hc (Units.ext (by simpa using h1))

/-- The split torus is an endoscopic group of `GL₂` that is not elliptic.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
theorem not_isElliptic_unitaryTriple {c : ℂˣ} (hc : c ≠ 1) (h : ∀ σ, ε σ = -1 → c * c = 1)
    {V : Type w} (D : V → Subgroup Γ) (hε1 : ∀ σ, ε σ = 1) :
    ¬ (unitaryTriple ε hε c hc h D).IsElliptic := by
  intro hell
  refine torusPair_notMem_center hc (hell ⟨torusPair 1 c, ?_, rfl⟩)
  have hS : {p | p ∈ Subgroup.center (Points ℂ (AddMonoidAlgebra ℂ XG) ℂ) ∧
      ∀ σ, complexPointsAction (unitaryOneSqAction ε) σ p = p} = Set.univ :=
    Set.eq_univ_of_forall fun p => ⟨Subgroup.mem_center_iff.2 fun q => by
      obtain ⟨a, b, rfl⟩ := exists_torusPair p
      obtain ⟨a', b', rfl⟩ := exists_torusPair q
      rw [torusPair_mul, torusPair_mul, mul_comm a, mul_comm b], fun σ =>
        act_unitaryOneSq_one (hε1 σ) p⟩
  change torusPair 1 c ∈ identityComponent {p | p ∈ Subgroup.center _ ∧
    ∀ σ, complexPointsAction (unitaryOneSqAction ε) σ p = p}
  let _ := LanglandsDual.pointsTopology ℂ (AddMonoidAlgebra ℂ XG)
  rw [hS, identityComponent, connectedComponentIn_univ, connectedComponent_one_eq_univ torusSplit]
  exact Set.mem_univ _

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem swapPoint_mul_self : swapPoint * swapPoint = 1 := by
  refine point_ext fun i j => (entry_mul _ _ i j).trans ?_
  have h1 : entry 1 i j = if i = j then 1 else 0 := by
    change (1 : Points ℂ (GL2 ℂ) ℂ).toAlgHom (x i j) = _
    rw [Points.toAlgHom_one_apply]
    exact (congrArg _ (counit_x i j)).trans (by split_ifs <;> simp)
  refine Eq.trans ?_ h1.symm
  simp only [entry_swapPoint]
  fin_cases i <;> fin_cases j <;> simp

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- `-1` is central in `GL₂`. -/
theorem negOne_mem_center :
    complexPointsMap (torusGL2 ℂ) (torusPair (-1) (-1)) ∈ Subgroup.center (Points ℂ (GL2 ℂ) ℂ) := by
  refine Subgroup.mem_center_iff.2 fun g => point_ext fun i j => ?_
  refine (entry_mul _ _ i j).trans (Eq.trans ?_ (entry_mul _ _ i j).symm)
  simp only [entry_torusPair]
  fin_cases i <;> fin_cases j <;> simp

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem torusPair_one : torusPair 1 1 = 1 := by
  have h := torusPair_mul 1 1 1 1
  rw [mul_one] at h
  exact mul_eq_left.1 h

/-- The exchange of the two factors of the torus, on characters. -/
def swapCharacters : AddMonoidAlgebra ℂ XG →ₐc[ℂ] AddMonoidAlgebra ℂ XG :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ
    ((LinearEquiv.prodComm ℤ ℤ ℤ).dualMap : XG →ₗ[ℤ] XG).toAddMonoidHom

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem swapCharacters_comp : swapCharacters.comp swapCharacters = BialgHom.id ℂ _ := by
  rw [swapCharacters, ← AddMonoidAlgebra.mapDomainBialgHom_comp]
  exact AddMonoidAlgebra.mapDomainBialgHom_id

/-- The exchange of the two factors of the torus. -/
def torusSwap : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ ≃* Points ℂ (AddMonoidAlgebra ℂ XG) ℂ where
  toFun := AlgebraicGroup.Sanity.precompPoints swapCharacters ℂ
  invFun := AlgebraicGroup.Sanity.precompPoints swapCharacters ℂ
  left_inv := AlgebraicGroup.Sanity.precompPoints_precompPoints _ swapCharacters_comp ℂ
  right_inv := AlgebraicGroup.Sanity.precompPoints_precompPoints _ swapCharacters_comp ℂ
  map_mul' := map_mul _

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem torusSwap_torusPair (a b : ℂˣ) : torusSwap (torusPair a b) = torusPair b a := by
  refine torus_ext fun χ => ?_
  change (torusPair a b).val.ofConv (swapCharacters (AddMonoidAlgebra.single χ 1)) = _
  rw [swapCharacters, AddMonoidAlgebra.mapDomainBialgHom_single, torusPair_apply, torusPair_apply,
    mul_comm]
  rfl

/-- Isomorphisms between the triples `(1, c)` and `(1, c')` in explicit terms. -/
theorem iso_unitaryTriple_iff {c c' : ℂˣ} (hc : c ≠ 1) (hc' : c' ≠ 1)
    (h : ∀ σ, ε σ = -1 → c * c = 1) (h' : ∀ σ, ε σ = -1 → c' * c' = 1) {V : Type w}
    (D : V → Subgroup Γ)
    (β : Points ℂ (AddMonoidAlgebra ℂ XG) ℂ ≃* Points ℂ (AddMonoidAlgebra ℂ XG) ℂ)
    (g : Points ℂ (GL2 ℂ) ℂ) :
    (unitaryTriple ε hε c hc h D).IsIsoVia (unitaryTriple ε hε c' hc' h' D) β g ↔
      (∀ σ, ∃ q, ∀ p, β (complexPointsAction (unitaryOneSqAction ε) σ p) =
        q * complexPointsAction (unitaryOneSqAction ε) σ (β p) * q⁻¹) ∧
      (∀ p, complexPointsMap (torusGL2 ℂ) (β p) = g * complexPointsMap (torusGL2 ℂ) p * g⁻¹) ∧
        complexPointsMap (torusGL2 ℂ) (β (torusPair 1 c)) *
          (complexPointsMap (torusGL2 ℂ) (torusPair 1 c'))⁻¹ ∈ Subgroup.center _ :=
  Iff.rfl

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem negOne_ne_one : (-1 : ℂˣ) ≠ 1 := fun h => by
  have := congrArg Units.val h
  norm_num at this

/-- The endoscopic triple of `U(1) × U(1)` for `U(2)`, with `s = (1, -1)`. -/
abbrev signTriple {V : Type w} (D : V → Subgroup Γ) : EndoscopicTriple (unitaryTwo ε hε) D :=
  unitaryTriple ε hε (-1) negOne_ne_one (fun _ _ => by rw [neg_mul_neg, one_mul]) D

/-- The exchange of the two factors is an automorphism of the triple. -/
theorem swapPoint_mem_autSet {V : Type w} (D : V → Subgroup Γ) :
    swapPoint ∈ (signTriple ε hε D).autSet := by
  refine ⟨torusSwap, (iso_unitaryTriple_iff ε hε _ _ _ _ D _ _).2
    ⟨fun σ => ⟨1, fun p => ?_⟩, fun p => ?_, ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := exists_torusPair p
    rw [one_mul, inv_one, mul_one, torusSwap_torusPair]
    rcases Int.units_eq_one_or (ε σ) with hσ | hσ
    · exact ((congrArg torusSwap (act_unitaryOneSq_one hσ _)).trans (torusSwap_torusPair a b)).trans
        (act_unitaryOneSq_one hσ _).symm
    · exact ((congrArg torusSwap (act_unitaryOneSq_neg hσ a b)).trans
        (torusSwap_torusPair _ _)).trans (act_unitaryOneSq_neg hσ b a).symm
  · obtain ⟨a, b, rfl⟩ := exists_torusPair p
    rw [torusSwap_torusPair]
    exact (swapPoint_conj a b).symm
  · have hinv : (torusPair 1 (-1))⁻¹ = torusPair 1 (-1) := inv_eq_of_mul_eq_one_right (by
      rw [torusPair_mul, one_mul, neg_mul_neg, one_mul, torusPair_one])
    rw [torusSwap_torusPair, ← map_inv, ← map_mul, hinv, torusPair_mul, mul_one, one_mul]
    exact negOne_mem_center

/-- An automorphism of the triple `U(1) × U(1)` normalises the torus. -/
theorem mem_range_of_mem_autSet {V : Type w} (D : V → Subgroup Γ) {g : Points ℂ (GL2 ℂ) ℂ}
    (hg : g ∈ (signTriple ε hε D).autSet) :
    g ∈ (complexPointsMap (torusGL2 ℂ)).range ∨
      swapPoint⁻¹ * g ∈ (complexPointsMap (torusGL2 ℂ)).range := by
  obtain ⟨β, hβ⟩ := hg
  obtain ⟨a, b, hab⟩ := exists_torusPair (β (torusPair 1 (-1)))
  have h1 := eq_mul_inv_iff_mul_eq.1 ((congrArg (complexPointsMap (torusGL2 ℂ)) hab).trans
    (((iso_unitaryTriple_iff ε hε _ _ _ _ D β g).1 hβ).2.1 (torusPair 1 (-1))))
  have e00 := congrArg (fun p => entry p 0 0) h1
  have e01 := congrArg (fun p => entry p 0 1) h1
  have e10 := congrArg (fun p => entry p 1 0) h1
  have e11 := congrArg (fun p => entry p 1 1) h1
  simp only [entry_mul, entry_torusPair] at e00 e01 e10 e11
  simp at e00 e01 e10 e11
  have hd := congrArg g.val.ofConv (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one] at hd
  have hz : ∀ u v : ℂ, u = -1 → u * v = v → v = 0 := fun u v hu huv => by
    rw [hu] at huv
    linear_combination (-1 / 2 : ℂ) * huv
  by_cases h01 : entry g 0 1 = 0
  · have h11 : entry g 1 1 ≠ 0 := fun h0 => by simp_all
    have hb : (b : ℂ) = -1 := mul_right_cancel₀ h11 (by rw [e11, neg_one_mul])
    exact Or.inl (mem_range_of_diagonal h01 (hz _ _ hb e10))
  · have ha : (a : ℂ) = -1 := mul_right_cancel₀ h01 (by rw [e01, neg_one_mul])
    have h00 := hz _ _ ha e00
    have h10 : entry g 1 0 ≠ 0 := fun h0 => by simp_all
    have hb : (b : ℂ) = 1 := mul_right_cancel₀ h10 (by rw [e10, one_mul])
    have h11 : entry g 1 1 = 0 := by
      rw [hb, one_mul] at e11
      linear_combination (1 / 2 : ℂ) * e11
    rw [inv_eq_of_mul_eq_one_right swapPoint_mul_self]
    refine Or.inr (mem_range_of_diagonal ?_ ?_)
    · rw [entry_mul, entry_swapPoint, entry_swapPoint]
      simp [h11]
    · rw [entry_mul, entry_swapPoint, entry_swapPoint]
      simp [h00]

/-- `Out` of `U(1) × U(1)` in `U(2)` has two elements, the second being the exchange of the factors.
Catalogue: nt-def-kottwitz-s-constant-g-h. -/
theorem card_out_signTriple {V : Type w} (D : V → Subgroup Γ) :
    Nat.card (signTriple ε hε D).Out = 2 := by
  have hout : (signTriple ε hε D).Out =
      {QuotientGroup.mk 1, QuotientGroup.mk swapPoint} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      rcases mem_range_of_mem_autSet ε hε D hg with hr | hr
      · exact Or.inl (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem hr))
      · exact Or.inr (QuotientGroup.eq.2 hr).symm
    · rintro _ (rfl | rfl)
      · exact ⟨1, one_mem_autSet _, rfl⟩
      · exact ⟨swapPoint, swapPoint_mem_autSet ε hε D, rfl⟩
  rw [hout, Nat.card_coe_set_eq, Set.ncard_pair]
  intro heq
  obtain ⟨p, hp⟩ := QuotientGroup.eq.1 heq
  obtain ⟨a, b, rfl⟩ := exists_torusPair p
  have h01 := congrArg (fun p => entry p 0 1) (hp.trans
    (show (1 : Points ℂ (GL2 ℂ) ℂ)⁻¹ * swapPoint = swapPoint by rw [inv_one, one_mul]))
  exact zero_ne_one ((entry_torusPair a b 0 1).symm.trans (h01.trans (entry_swapPoint 0 1)))

/-- `ι(U(2), U(1) × U(1)) = τ(U(2)) τ(U(1) × U(1))⁻¹ |Out|⁻¹ = 2 · ¼ · ½ = ¼`.
Catalogue: nt-def-kottwitz-s-constant-g-h. -/
theorem kottwitzConstant_signTriple {V : Type w} (D : V → Subgroup Γ) :
    (signTriple ε hε D).kottwitzConstant 2 4 = 1 / 4 := by
  rw [EndoscopicTriple.kottwitzConstant, card_out_signTriple]
  norm_num

/-- For the split torus of `GL₂` the elements `s = (1, -1)` and `s = (1, c)` with `c ≠ -1` give
triples that are not isomorphic, although `Ĥ` and `η` are the same.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
theorem not_iso_unitaryTriple {c : ℂˣ} (hc : c ≠ 1) (hc2 : c ≠ -1)
    (h : ∀ σ, ε σ = -1 → c * c = 1) {V : Type w} (D : V → Subgroup Γ) :
    ¬ (signTriple ε hε D).Iso (unitaryTriple ε hε c hc h D) := by
  rintro ⟨β, g, hβ⟩
  obtain ⟨-, h2, h3⟩ := (iso_unitaryTriple_iff ε hε negOne_ne_one hc _ h D β g).1 hβ
  obtain ⟨a, b, hab⟩ := exists_torusPair (β (torusPair 1 (-1)))
  have h1 := eq_mul_inv_iff_mul_eq.1 ((congrArg (complexPointsMap (torusGL2 ℂ)) hab).trans
    (h2 (torusPair 1 (-1))))
  have hinv : (torusPair 1 c)⁻¹ = torusPair 1 c⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [torusPair_mul, one_mul, mul_inv_cancel, torusPair_one])
  have hz : complexPointsMap (torusGL2 ℂ) (torusPair a (b * c⁻¹)) ∈
      Subgroup.center (Points ℂ (GL2 ℂ) ℂ) := by
    refine cast (congrArg (· ∈ Subgroup.center (Points ℂ (GL2 ℂ) ℂ)) ?_) h3
    refine ((congrArg (fun p => complexPointsMap (torusGL2 ℂ) p *
      (complexPointsMap (torusGL2 ℂ) (torusPair 1 c))⁻¹) hab).symm.trans ?_)
    rw [← map_inv, hinv, ← map_mul, torusPair_mul, mul_one]
  have e := congrArg (fun p => entry p 0 1) (Subgroup.mem_center_iff.1 hz swapPoint)
  have e00 := congrArg (fun p => entry p 0 0) h1
  have e01 := congrArg (fun p => entry p 0 1) h1
  have e10 := congrArg (fun p => entry p 1 0) h1
  have e11 := congrArg (fun p => entry p 1 1) h1
  simp only [entry_mul, entry_torusPair, entry_swapPoint] at e e00 e01 e10 e11
  simp at e e00 e01 e10 e11
  have hd := congrArg g.val.ofConv (det_mul_dinv (k := ℂ))
  simp only [map_mul, map_sub, map_one] at hd
  have hb : (b : ℂ) = a * c := by rw [← e, inv_mul_cancel_right₀ c.ne_zero]
  have hcc : (c : ℂ) ≠ -1 := fun h0 => hc2 (Units.ext (by simpa using h0))
  rw [hb] at e10 e11
  by_cases h00 : entry g 0 0 = 0
  · have h01 : entry g 0 1 ≠ 0 := fun h0 => by simp_all
    have h10 : entry g 1 0 ≠ 0 := fun h0 => by simp_all
    have ha : (a : ℂ) = -1 := mul_right_cancel₀ h01 (by rw [e01, neg_one_mul])
    have hac : (a : ℂ) * c = 1 := mul_right_cancel₀ h10 (by rw [e10, one_mul])
    exact hcc (by linear_combination -hac + (c : ℂ) * ha)
  · have ha : (a : ℂ) = 1 := mul_right_cancel₀ h00 (by rw [e00, one_mul])
    have h01 : entry g 0 1 = 0 := by
      linear_combination (1 / 2 : ℂ) * e01 - (1 / 2) * entry g 0 1 * ha
    have h11 : entry g 1 1 ≠ 0 := fun h0 => by simp_all
    have hac : (a : ℂ) * c = -1 := mul_right_cancel₀ h11 (by rw [e11, neg_one_mul])
    exact hcc (by linear_combination hac - (c : ℂ) * ha)

/-- The isomorphism `Gal(ℂ/ℝ) → {±1}`. -/
def conjSign : (ℂ ≃ₐ[ℝ] ℂ) →* ℤˣ := by
  classical
  refine MonoidHom.mk' (fun σ => if σ = 1 then 1 else -1) fun σ τ => ?_
  have h : ∀ σ : ℂ ≃ₐ[ℝ] ℂ, σ = 1 ∨ σ = Complex.conjAe := fun σ =>
    (Complex.real_algHom_eq_id_or_conj σ).imp (fun h => AlgEquiv.ext (AlgHom.congr_fun h))
      fun h => AlgEquiv.ext (AlgHom.congr_fun h)
  have h1 : Complex.conjAe * Complex.conjAe = 1 := AlgEquiv.ext Complex.conj_conj
  rcases h σ with rfl | rfl <;> rcases h τ with rfl | rfl <;> simp only [mul_one, one_mul, h1] <;>
    split_ifs <;> rfl

theorem conjSign_conj : conjSign Complex.conjAe = -1 := by
  refine if_neg fun h => ?_
  have := AlgEquiv.congr_fun h Complex.I
  simp [Complex.ext_iff] at this
  norm_num at this

theorem isOpen_ker_conjSign : IsOpen (conjSign.ker : Set (ℂ ≃ₐ[ℝ] ℂ)) := by
  have := krullTopology_discreteTopology_of_finiteDimensional ℝ ℂ
  exact isOpen_discrete _

/-- The group `U(1) × U(1)` is an elliptic endoscopic group of the unitary group `U(2)` of `ℂ/ℝ`.
Catalogue: nt-def-endoscopic-triple. -/
theorem isElliptic_signTriple_real :
    (signTriple conjSign isOpen_ker_conjSign fun _ : Unit => ⊤).IsElliptic :=
  isElliptic_unitaryTriple _ _ _ _ _ conjSign_conj

end UnitaryTwo

/-- A place at which localisation is an isomorphism kills `ker¹`.
Catalogue: nt-def-kottwitz-s-ker-1. -/
theorem kerOne_subset_trivial {Γ A : Type} [Group Γ] [TopologicalSpace Γ] [Group A]
    {ρ : Γ →* MulAut A} (L : GaloisLocalisation.{0, 0, 0} Γ A ρ) (v₀ : L.V)
    (hi : Function.Surjective (L.i v₀)) (hj : Function.Bijective (L.j v₀)) (x : GaloisH1 Γ A ρ)
    (hx : x ∈ L.kerOne) :
    x = Quotient.mk _ ⟨1, by exact IsLocallyConstant.const (1 : A), fun σ τ => by simp⟩ := by
  obtain ⟨c, rfl, hc⟩ := hx
  obtain ⟨b, hb⟩ := hc v₀
  obtain ⟨a, rfl⟩ := hj.2 b
  have hτ : ∀ τ, c.1 τ = a⁻¹ * ρ τ a := fun τ => by
    obtain ⟨σ, rfl⟩ := hi τ
    apply hj.1
    rw [hb σ, map_mul, map_inv, L.equivariant]
  apply Quotient.sound
  refine ⟨a⁻¹, fun τ => ?_⟩
  show (1 : A) = a⁻¹⁻¹ * c.1 τ * ρ τ a⁻¹
  rw [hτ, map_inv]; group

/-- With no places, `ker¹` is all of `H¹`.
Catalogue: nt-def-kottwitz-s-ker-1. -/
theorem kerOne_eq_univ_of_isEmpty {Γ A : Type} [Group Γ] [TopologicalSpace Γ] [Group A]
    {ρ : Γ →* MulAut A} (L : GaloisLocalisation.{0, 0, 0} Γ A ρ) [IsEmpty L.V] :
    L.kerOne = Set.univ :=
  Set.eq_univ_of_forall fun x => Quotient.inductionOn x fun c => ⟨c, rfl, isEmptyElim⟩

/-- The swap matrix as a unit. -/
def swapUnit (α : Type*) [CommRing α] : (Matrix (Fin 2) (Fin 2) α)ˣ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- `(-1, w)` with `w` the antidiagonal swap lies in `G_{(2)}`: `w Φ₂ ᵗw^c = -Φ₂` because
`Φ₂ = [[0, 1], [-1, 0]]` is alternating.
Catalogue: nt-con-the-quasi-split-group-g-n. -/
theorem neg_one_swap_mem {F : Type*} [Field F] [NumberField F] (c : F ≃ₐ[ℚ] F) (R : Type*)
    [CommRing R] [Algebra ℚ R] :
    ((-1 : Rˣ), fun _ => swapUnit (R ⊗[ℚ] F)) ∈
      quasiSplitUnitarySimilitude F c (fun _ : Fin 1 => 2) R := by
  intro i
  dsimp only
  rw [show algebraMap R (R ⊗[ℚ] F) ((-1 : Rˣ) : R) = -1 by
    simp only [Units.val_neg, Units.val_one, map_neg, map_one]]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [swapUnit, Matrix.alternatingAntidiagonal, Matrix.tensorConj, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `G_{(1)}(R)` contains `(1, u)` for every norm-one unit `u · c(u) = 1` of `R ⊗ F`.
Catalogue: nt-con-the-quasi-split-group-g-n. -/
theorem unitary_mem {F : Type*} [Field F] [NumberField F] (c : F ≃ₐ[ℚ] F) (R : Type*)
    [CommRing R] [Algebra ℚ R] (u : (R ⊗[ℚ] F)ˣ)
    (hu : (u : R ⊗[ℚ] F) * Algebra.TensorProduct.map (AlgHom.id ℚ R) c.toAlgHom u = 1) :
    ((1 : Rˣ), fun _ => Units.map (Matrix.scalar (Fin 1) : R ⊗[ℚ] F →+* _).toMonoidHom u) ∈
      quasiSplitUnitarySimilitude F c (fun _ : Fin 1 => 1) R := by
  intro i
  dsimp only
  rw [show algebraMap R (R ⊗[ℚ] F) ((1 : Rˣ) : R) = 1 by simp only [Units.val_one, map_one]]
  ext a b
  fin_cases a; fin_cases b
  simpa [Matrix.alternatingAntidiagonal, Matrix.tensorConj, Matrix.mul_apply] using hu

/-- Degenerate case: for the empty vector `n⃗` the group is all of `R^×` (the similitude factor).
Catalogue: nt-con-the-quasi-split-group-g-n. -/
theorem mem_of_empty {F : Type*} [Field F] [NumberField F] (c : F ≃ₐ[ℚ] F) (R : Type*)
    [CommRing R] [Algebra ℚ R] (x : Rˣ × ∀ i : Fin 0, (Matrix (Fin (Fin.elim0 i))
      (Fin (Fin.elim0 i)) (R ⊗[ℚ] F))ˣ) : x ∈ quasiSplitUnitarySimilitude F c Fin.elim0 R :=
  fun i => i.elim0

/-- An L-morphism extending `η` forces the `Ĝ`-conjugacy class of `η` to be `W`-stable:
`η(ρH(w) h) = g_w ρG(w)(η h) g_w⁻¹` with `g_w` the `Ĝ`-part of the image of `w`.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem LMorphism.eta_conj {W Hhat Ghat : Type} [Group W] [TopologicalSpace W] [Group Hhat]
    [TopologicalSpace Hhat] [Group Ghat] [TopologicalSpace Ghat] {ρH : W →* MulAut Hhat}
    {ρG : W →* MulAut Ghat} {η : Hhat →* Ghat} (φ : LMorphism ρH ρG η) (w : W) (h : Hhat) :
    η (ρH w h) = (φ.toHom (.inr w)).left * ρG w (η h) * (φ.toHom (.inr w)).left⁻¹ := by
  have hc : φ.toHom (.inr w⁻¹) = (φ.toHom (.inr w))⁻¹ := by
    rw [map_inv SemidirectProduct.inr w, map_inv]
  have e := congrArg (fun x => (φ.toHom x).left) (SemidirectProduct.inl_aut (φ := ρH) w h)
  simp only [map_mul, hc] at e
  rw [φ.toHom_inl, φ.toHom_inl] at e
  simp only [SemidirectProduct.left_inl, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, φ.right_toHom,
    SemidirectProduct.right_inr] at e
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at e
  exact e

/-- The cocycle `a : W → Ĝ` of an L-morphism, `η̃(w) = a(w) ⋊ w`, is continuous.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem LMorphism.continuous_cocycle {W Hhat Ghat : Type} [Group W] [TopologicalSpace W]
    [Group Hhat] [TopologicalSpace Hhat] [Group Ghat] [TopologicalSpace Ghat]
    {ρH : W →* MulAut Hhat} {ρG : W →* MulAut Ghat} {η : Hhat →* Ghat} (φ : LMorphism ρH ρG η) :
    Continuous fun w => (φ.toHom (.inr w)).left :=
  (continuous_fst.comp φ.continuous_toHom).comp (Continuous.prodMk_right (1 : Hhat))

/-- The homomorphism `η` that an L-morphism extends is continuous.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem LMorphism.continuous_eta {W : Type u} [Group W] [TopologicalSpace W]
    {Hhat Ghat : Type v} [Group Hhat] [TopologicalSpace Hhat] [Group Ghat] [TopologicalSpace Ghat]
    {ρH : W →* MulAut Hhat} {ρG : W →* MulAut Ghat} {η : Hhat →* Ghat} (φ : LMorphism ρH ρG η) :
    Continuous η :=
  ((continuous_fst.comp φ.continuous_toHom).comp (Continuous.prodMk_left (1 : W))).congr fun h =>
    congrArg SemidirectProduct.left (φ.toHom_inl h)

/-- The L-morphism `(h, w) ↦ (h χ(w), w)` from `ᴸGL₁ = ℂˣ × W` to itself that a continuous character
`χ : W → ℂˣ` of the Weil group defines: twisting by the character of `GL₁(F)` or of the ideles that
corresponds to `χ`. -/
def charLMorphism {W : Type} [Group W] [TopologicalSpace W] (χ : W →* ℂˣ) (hχ : Continuous χ) :
    LMorphism (1 : W →* MulAut ℂˣ) (1 : W →* MulAut ℂˣ) (MonoidHom.id ℂˣ) where
  toHom := MonoidHom.mk' (fun x => ⟨x.left * χ x.right, x.right⟩) fun x y => by
    refine SemidirectProduct.ext ?_ rfl
    change x.left * y.left * χ (x.right * y.right) = x.left * χ x.right * (y.left * χ y.right)
    rw [map_mul, mul_mul_mul_comm]
  right_toHom _ := rfl
  toHom_inl h := SemidirectProduct.ext
    (show h * χ 1 = h by rw [map_one, mul_one]) rfl
  continuous_toHom := (continuous_fst.mul (hχ.comp continuous_snd)).prodMk continuous_snd

/-- The L-morphisms `ᴸGL₁ → ᴸGL₁` that extend the identity of `ℂˣ` are given by the continuous
characters of `W`: for a homomorphism `χ : W → ℂˣ` there is one with `w ↦ χ(w) ⋊ w` exactly when `χ`
is continuous.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem exists_lMorphism_iff_continuous {W : Type} [Group W] [TopologicalSpace W]
    (χ : W →* ℂˣ) :
    (∃ φ : LMorphism (1 : W →* MulAut ℂˣ) (1 : W →* MulAut ℂˣ) (MonoidHom.id ℂˣ),
      ∀ w, (φ.toHom (.inr w)).left = χ w) ↔ Continuous χ :=
  ⟨fun ⟨φ, h⟩ => (LMorphism.continuous_cocycle φ).congr h, fun hχ =>
    ⟨charLMorphism χ hχ, fun w => one_mul (χ w)⟩⟩

/-- Degenerate case: the identity of `ᴸH` is an L-morphism extending `id : Ĥ → Ĥ`.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem LMorphism.nonempty_id {W Hhat : Type} [Group W] [TopologicalSpace W] [Group Hhat]
    [TopologicalSpace Hhat] (ρ : W →* MulAut Hhat) :
    Nonempty (LMorphism ρ ρ (MonoidHom.id Hhat)) :=
  ⟨{ toHom := MonoidHom.id _, right_toHom := fun _ => rfl, toHom_inl := fun _ => rfl
     continuous_toHom := continuous_fst.prodMk continuous_snd }⟩

/-- Non-instance: with `W = Aut(ℤ)` acting on `Ĝ = ℤ` by inversion and trivially on `Ĥ = ℤ`, no
L-morphism extends `id : Ĥ → Ĝ` (the `Ĝ`-conjugacy class of `η` is not `W`-stable).
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem LMorphism.isEmpty_of_not_stable [TopologicalSpace (MulAut (Multiplicative ℤ))] :
    IsEmpty (LMorphism (1 : MulAut (Multiplicative ℤ) →* MulAut (Multiplicative ℤ))
      (MonoidHom.id _) (MonoidHom.id (Multiplicative ℤ))) := by
  refine ⟨fun φ => ?_⟩
  have e := LMorphism.eta_conj φ (MulEquiv.inv _) (Multiplicative.ofAdd 1)
  rw [mul_right_comm, mul_inv_cancel, one_mul] at e
  have e' := congrArg Multiplicative.toAdd e
  simp only [MonoidHom.one_apply, MulAut.one_apply, MonoidHom.id_apply, MulEquiv.inv_apply,
    toAdd_inv, toAdd_ofAdd] at e'
  omega

/-- `φ^H` is the product of its three components: `2 · 3 · 5 = 30`.
Catalogue: nt-def-the-endoscopic-test-function-h. -/
theorem endoscopicTestFunction_const :
    endoscopicTestFunction (fun _ : Unit => (2 : ℤ)) (fun _ : Unit => 3) (fun _ : Unit => 5)
      ((), (), ()) = 30 := by
  norm_num [endoscopicTestFunction]

/-- `φ^H` vanishes when its archimedean component does.
Catalogue: nt-def-the-endoscopic-test-function-h. -/
theorem endoscopicTestFunction_zero {HA Hp HI Ω : Type*} [CommRing Ω] (φA : HA → Ω)
    (φp : Hp → Ω) : endoscopicTestFunction φA φp (0 : HI → Ω) = 0 := by
  funext x; simp [endoscopicTestFunction]

end

end Endoscopy.Sanity
