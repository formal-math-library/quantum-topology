import Canon.Lemmas.StatementNotions.CoherentAction
import Canon.Models.StatementNotions.CoherentAction
import Canon.StatementNotions.CoherentAction
import Canon.StatementNotions.OneBall

/-!
# Tests for actions that are associative up to coherent homotopy

* Associative actions are coherent, and so are the chain maps homotopic to them.
* A coherent action is associative on homology.  Hence twice the action of the unit complex is not
  coherent.
* A coherent action need not be associative.
* An action that is associative up to one homotopy need not be coherent.
-/

noncomputable section

namespace PLBlob.CoherentActionSanity

open CategoryTheory MonoidalCategory DirectSum ChainFactorization FieldTheoryResults.BlobAction
open StatementNotions.SimplicialMonoid
open scoped MonObj

universe u

variable {K : Type u} [CommRing K] {A : Mon (ChainComplex (ModuleCat.{u} K) ℕ)}
  {B : ChainComplex (ModuleCat.{u} K) ℕ}

/-- Associative actions are coherent. -/
theorem of_assoc (e : A.X ⊗ B ⟶ B) (h : μ[A.X] ▷ B ≫ e = (α_ _ _ _).hom ≫ A.X ◁ e ≫ e) :
    IsCoherentAction e := .of_homotopy h (.refl e)

/-- Chain maps that are homotopic to associative actions are coherent. -/
theorem of_homotopy {e e₀ : A.X ⊗ B ⟶ B}
    (h : μ[A.X] ▷ B ≫ e₀ = (α_ _ _ _).hom ≫ A.X ◁ e₀ ≫ e₀) (he : Homotopy e e₀) :
    IsCoherentAction e := .of_homotopy h he

/-- The operation with two inputs of an A∞ module is a homotopy between the two ways to act with two
elements; on cycles it gives a boundary. -/
theorem totalD_op_two (m : AInfinityModule A B) {p q : ℕ} (a : A.X.X p) (b : A.X.X q)
    (y : totalModule B) (ha : (A.X.d p (p - 1)).hom a = 0) (hb : (A.X.d q (q - 1)).hom b = 0)
    (hy : totalD B y = 0) :
    totalD B (m.op 2 ![lof K ℕ (fun n => A.X.X n) p a, lof K ℕ (fun n => A.X.X n) q b] y) =
      m.op 1 ![lof K ℕ (fun n => A.X.X n) p a] (m.op 1 ![lof K ℕ (fun n => A.X.X n) q b] y) -
        m.op 1 ![lof K ℕ (fun n => A.X.X n) (p + q)
          (pairing μ[A.X] (rfl : p + q = p + q) a b)] y := by
  have h := m.relation 1 ![p, q] ![lof K ℕ (fun n => A.X.X n) p a, lof K ℕ (fun n => A.X.X n) q b]
    (fun i => by fin_cases i <;> exact LinearMap.mem_range_self _ _) y
  have e0 (v : Fin 0 → totalModule A.X) : m.op 0 v = totalD B := by
    rw [Subsingleton.elim v Fin.elim0, m.op_zero]
  have e1 (v : Fin 1 → totalModule A.X) : v = ![v 0] := funext fun i => by fin_cases i; rfl
  have e2 (v w : totalModule A.X) : Fin.contractNth 0 (fun x y => totalMul A x y) ![v, w] =
    ![totalMul A v w] := e1 _
  simp [Fin.sum_univ_succ, Finset.sum_filter, e0, Fin.castLE, totalD_lof, ha, hb, hy, e2] at h
  rw [totalMul_eq_totalPairing, totalPairing_lof _ rfl, e1 fun _ => lof K ℕ (fun n => A.X.X n) p a,
    e1 fun _ => lof K ℕ (fun n => A.X.X n) q b] at h
  simp [pow_add, pow_mul] at h
  rw [← sub_eq_zero, ← h]
  module

/-- A coherent action is associative on cycles up to boundaries. -/
theorem exists_boundary {e : A.X ⊗ B ⟶ B} (he : IsCoherentAction e) {p q r : ℕ} {a : A.X.X p}
    {b : A.X.X q} {y : B.X r} (ha : (A.X.d p (p - 1)).hom a = 0) (hb : (A.X.d q (q - 1)).hom b = 0)
    (hy : (B.d r (r - 1)).hom y = 0) : ∃ z, (B.d (p + q + r + 1) (p + q + r)).hom z =
      pairing e (add_assoc p q r).symm a (pairing e rfl b y) -
        pairing e rfl (pairing μ[A.X] (rfl : p + q = p + q) a b) y := by
  obtain ⟨m, hm⟩ := he
  have h := totalD_op_two m a b (lof K ℕ (fun n => B.X n) r y) ha hb
    (by rw [totalD_lof, hy, map_zero])
  rw [hm, hm, hm, ← totalPairing_lof e rfl a, totalPairing_lof e (add_assoc p q r).symm a,
    ← map_sub] at h
  obtain ⟨z, hz⟩ := m.degree 2 ![p, q] (Fin.cons a (Fin.cons b finZeroElim)) r y
  have hv : (fun i => lof K ℕ (fun n => A.X.X n) (![p, q] i)
      (Fin.cons (α := fun i => A.X.X (![p, q] i)) a (Fin.cons b finZeroElim) i)) =
        ![lof K ℕ (fun n => A.X.X n) p a, lof K ℕ (fun n => A.X.X n) q b] := by
    funext i; fin_cases i <;> rfl
  rw [hv] at hz
  have hn : ∑ i, ![p, q] i + r + 2 - 1 = p + q + r + 1 := by simp
  rw [← hz] at h
  generalize ∑ i, ![p, q] i + r + 2 - 1 = n at hn z hz h
  subst hn
  exact ⟨z, DirectSum.of_injective (p + q + r) ((totalD_lof z).symm.trans h)⟩

variable (K) in
/-- The generator of the unit complex. -/
def one : (𝟙_ (ChainComplex (ModuleCat.{u} K) ℕ)).X 0 :=
  (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of K K)).inv.hom (1 : K)

/-- The generator acts as the identity. -/
theorem pairing_one (X : ChainComplex (ModuleCat.{u} K) ℕ) {n : ℕ} (x : X.X n) :
    pairing (λ_ X).hom (zero_add n) (one K) x = x := by
  have h : unitHom (one K) = 𝟙 _ := by
    refine HomologicalComplex.from_single_hom_ext ?_
    have h' : ModuleCat.ofHom (LinearMap.toSpanSingleton K _ (one K)) =
        (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of K K)).inv :=
      ModuleCat.hom_ext (LinearMap.ext_ring (one_smul K _))
    rw [unitHom, HomologicalComplex.mkHomFromSingle_f, h']
    exact Iso.hom_inv_id _
  exact (StatementNotions.ChainPairing.unit_left_iff (one K) (λ_ X).hom (𝟙 X)).1
    (by rw [h, id_whiskerRight, Category.id_comp, Category.comp_id]) x

theorem coefficient_one :
    (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of ℤ ℤ)).hom.hom (one ℤ) = (1 : ℤ) :=
  congr(ModuleCat.Hom.hom $((HomologicalComplex.singleObjXSelf (.down ℕ) 0
    (ModuleCat.of ℤ ℤ)).inv_hom_id) (1 : ℤ))

/-- Twice the action of the unit complex on itself is not coherent. -/
theorem not_isCoherentAction : ¬ IsCoherentAction (A := Mon.trivial (ChainComplex (ModuleCat ℤ) ℕ))
    (B := 𝟙_ _) ((2 : ℤ) • (λ_ (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ))).hom) := by
  intro h
  have h0 (m : ℕ) (x : (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ)).X m) (n : ℕ) :
      ((𝟙_ (ChainComplex (ModuleCat ℤ) ℕ)).d m n).hom x = 0 :=
    congr(ModuleCat.Hom.hom $(HomologicalComplex.single_obj_d (.down ℕ) 0 (ModuleCat.of ℤ ℤ) m n) x)
  have h2 (x : (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ)).X 0) :
      pairing ((2 : ℤ) • (λ_ (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ))).hom) (zero_add 0) (one ℤ) x =
        (2 : ℤ) • x := by
    rw [pairing_apply, HomologicalComplex.zsmul_f_apply]
    exact congrArg ((2 : ℤ) • ·) (pairing_one _ x)
  obtain ⟨z, hz⟩ := exists_boundary h (a := one ℤ) (b := one ℤ) (y := one ℤ) (h0 _ _ _) (h0 _ _ _)
    (h0 _ _ _)
  have h3 : pairing μ[(Mon.trivial (ChainComplex (ModuleCat ℤ) ℕ)).X] (zero_add 0) (one ℤ) (one ℤ) =
    one ℤ := pairing_one _ _
  have h4 : (0 : (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ)).X 0) =
      (2 : ℤ) • ((2 : ℤ) • one ℤ) - (2 : ℤ) • one ℤ :=
    (h0 _ z _).symm.trans (hz.trans (congrArg₂ (· - ·) ((congrArg _ (h2 _)).trans (h2 _))
      ((congrArg (pairing ((2 : ℤ) • (λ_ _).hom) (zero_add 0) · (one ℤ)) h3).trans (h2 _))))
  have h5 := congrArg (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of ℤ ℤ)).hom.hom h4
  rw [map_zero, map_sub, map_zsmul, map_zsmul, coefficient_one] at h5
  exact absurd h5 (by decide)

/-- If the unit acts by `g` and the action is associative, then `g` is idempotent. -/
theorem comp_self_of_assoc {e : A.X ⊗ B ⟶ B} {g : B ⟶ B} (hg : η[A.X] ▷ B ≫ e = (λ_ B).hom ≫ g)
    (h : μ[A.X] ▷ B ≫ e = (α_ _ _ _).hom ≫ A.X ◁ e ≫ e) : g ≫ g = g := by
  let f : B ⟶ A.X ⊗ B := (λ_ B).inv ≫ η[A.X] ▷ B
  have hf : f ≫ e = g := by rw [Category.assoc, hg, Iso.inv_hom_id_assoc]
  have h1 : f ≫ A.X ◁ g = g ≫ f := by
    rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  calc g ≫ g = f ≫ A.X ◁ f ≫ A.X ◁ e ≫ e := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hf, reassoc_of% h1, hf]
    _ = f ≫ (A.X ◁ f ≫ freeAction A B) ≫ e := by
        simp only [freeAction, Category.assoc, h, Iso.inv_hom_id_assoc]
    _ = g := by rw [whiskerLeft_unit_freeAction, Category.id_comp, hf]

/-- A coherent action need not be associative: on a contractible complex the identity can act as
twice the identity. -/
theorem exists_not_assoc : ∃ (A : Mon (ChainComplex (ModuleCat ℤ) ℕ))
    (B : ChainComplex (ModuleCat ℤ) ℕ) (e : A.X ⊗ B ⟶ B), IsCoherentAction e ∧
      μ[A.X] ▷ B ≫ e ≠ (α_ _ _ _).hom ≫ A.X ◁ e ≫ e := by
  let B := identityCone (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ))
  have hB (f : B ⟶ B) : Homotopy f 0 := (Homotopy.ofEq (Category.comp_id f).symm).trans
    (((coneContraction _).compLeft f).trans (Homotopy.ofEq Limits.comp_zero))
  obtain ⟨e, he, h⟩ := exists_coherentAction (K := ℤ) (X := B) (embeddings ∅)
    (fun _ => (2 : ℤ) • 𝟙 B) fun _ => ⟨(hB _).trans (hB _).symm⟩
  refine ⟨(chainAlgebra ℤ).obj (embeddings ∅), B, e, he, fun h' => ?_⟩
  have h2 := comp_self_of_assoc (A := (chainAlgebra ℤ).obj (embeddings ∅)) (h ⟨1⟩) h'
  rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, ← sub_eq_zero, ← sub_smul] at h2
  let x : B.X 0 := ModuleCat.Hom.hom (HomologicalComplex.homotopyCofiber.inrX
    (𝟙 (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ))) 0) (one ℤ)
  have hx : coneSnd (𝟙_ _) 0 x = one ℤ :=
    congr(ModuleCat.Hom.hom $(HomologicalComplex.homotopyCofiber.inrX_sndX
      (𝟙 (𝟙_ (ChainComplex (ModuleCat ℤ) ℕ))) 0) (one ℤ))
  have h3 : (2 * 2 - 2 : ℤ) • x = 0 :=
    congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $h2 0) x)
  have h4 := congrArg (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of ℤ ℤ)).hom.hom
    (congrArg (coneSnd (𝟙_ _) 0) h3)
  rw [map_zsmul, hx, map_zsmul, coefficient_one, map_zero, map_zero] at h4
  exact absurd h4 (by decide)

/-- Associativity up to one homotopy does not make an action coherent: an endomorphism with
null-homotopic square is an action of the dual numbers up to homotopy, and a Toda bracket is the
obstruction to the next homotopy. -/
theorem exists_homotopic_assoc : ∃ (A : Mon (ChainComplex (ModuleCat ℤ) ℕ))
    (B : ChainComplex (ModuleCat ℤ) ℕ) (e : A.X ⊗ B ⟶ B),
      Nonempty (Homotopy (μ[A.X] ▷ B ≫ e) ((α_ _ _ _).hom ≫ A.X ◁ e ≫ e)) ∧
        ¬ IsCoherentAction e :=
  ⟨.mk (DualNumbers.dualNumbers ℤ), _, DualNumbers.action DualNumbers.step,
    DualNumbers.homotopic_assoc _ ⟨DualNumbers.stepHomotopy⟩, DualNumbers.not_isCoherentAction_step⟩

end PLBlob.CoherentActionSanity

end
