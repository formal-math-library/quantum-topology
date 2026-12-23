/-
Tests for Prym representations.
-/
import Canon.Lemmas.Links2.PrymRepresentation.Surface
import Canon.Published2.PrymRepresentation
import Canon.Published2.SurfaceWord.Basic.Sanity

/-!
# Tests for Prym representations

The deck transformations of the covering act by scalars.  A double covering of a closed surface of
genus `g + 1` has a Prym lattice of rank `2g`, on which a Dehn twist acts by a transvection.
-/

namespace Published2.PrymSanity

open Prym

variable {G R : Type*} [Group G] [CommRing R]

/-- Every automorphism preserves the trivial character. -/
theorem stabilizer_one : stabilizer (1 : G →* Rˣ) = ⊤ :=
  top_unique fun _ _ _ => rfl

/-- For the trivial character all homomorphisms are classes. -/
theorem isotypicPart_one : isotypicPart (1 : G →* Rˣ) = ⊤ := by
  refine top_unique fun f _ t x => ?_
  let t' : (1 : G →* Rˣ).ker := ⟨t, rfl⟩
  have h : Additive.ofMul (MulAut.conjNormal t x) = .ofMul t' + .ofMul x - .ofMul t' :=
    congrArg Additive.ofMul (Subtype.ext (div_eq_mul_inv _ _).symm)
  rw [h, map_sub, map_add, add_sub_cancel_left, MonoidHom.one_apply, Units.val_one, one_mul]

/-- Inner automorphisms preserve every character. -/
theorem conj_mem_stabilizer (χ : G →* Rˣ) (t : G) : MulAut.conj t ∈ stabilizer χ := fun x => by
  simp

/-- An automorphism carries the value of a class at a loop to the image of the loop. -/
theorem representation_apply (χ : G →* Rˣ) (φ : stabilizer χ) (f : isotypicPart χ) (x y : χ.ker)
    (h : φ.1 x = y) : (representation χ φ f).1 (.ofMul y) = f.1 (.ofMul x) :=
  congrArg (fun z => f.1 (.ofMul z)) (Subtype.ext (φ.1.symm_apply_eq.2 h.symm))

/-- The inner automorphism of `t`, a deck transformation of the covering, acts on the isotypic part
as a scalar. -/
theorem representation_conj (χ : G →* Rˣ) (t : G) (f : isotypicPart χ) :
    representation χ ⟨_, conj_mem_stabilizer χ t⟩ f = (χ t⁻¹).1 • f := by
  ext x
  refine (representation_apply χ _ f (MulAut.conjNormal t⁻¹ x) x ?_).trans (f.2 _ _)
  simp [mul_assoc]

/-- The exchange of the two sheets of a double covering acts on the Prym lattice as `-1`. -/
theorem representation_conj_eq_neg {g : ℕ} (χ : SurfaceGroup g →* ℤˣ) (t : SurfaceGroup g)
    (ht : χ t = -1) : ∃ h : MulAut.conj t ∈ stabilizer χ, ∀ f, representation χ ⟨_, h⟩ f = -f :=
  ⟨_, fun f => (representation_conj χ t f).trans (by simp [ht])⟩

/-- A double covering of a closed surface of genus `g + 1` has a Prym lattice of rank `2g`. -/
theorem exists_finrank_isotypicPart (g : ℕ) : ∃ χ : SurfaceGroup (g + 1) →* ℤˣ,
    χ (.of (.inr (Fin.last g))) = -1 ∧ Module.finrank ℤ (isotypicPart χ) = 2 * g := by
  have h : ∀ w ∈ ({SurfaceGroup.relator (g + 1)} : Set (FreeGroup _)), FreeGroup.lift
      (Sum.elim (fun _ => 1) fun i => if i = Fin.last g then (-1 : ℤˣ) else 1) w = 1 := by
    rintro _ rfl
    rw [Links.SurfaceWord.lift_relator]
    exact List.prod_eq_one fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      simp
  have h1 (x) := PresentedGroup.toGroup.of h (x := x)
  exact ⟨PresentedGroup.toGroup h, (h1 _).trans (if_pos rfl),
    Links.Prym.finrank_isotypicPart (fun i => h1 (.inl i)) fun i => h1 (.inr i)⟩

/-- A Dehn twist along the curve `b i` acts on the classes by a transvection. -/
theorem representation_twist {g : ℕ} (χ : SurfaceGroup g →* ℤˣ) (i : Fin g)
    (ha : χ (.of (.inl i)) = 1) (hb : χ (.of (.inr i)) = 1) :
    ∃ h : SurfaceWord.toClosed g (SurfaceWord.twist i) ∈ stabilizer χ, ∀ f : isotypicPart χ,
      (representation χ ⟨_, h⟩ f).1 (.ofMul ⟨_, ha⟩) =
        f.1 (.ofMul ⟨_, ha⟩) - f.1 (.ofMul ⟨_, hb⟩) := by
  let φ := SurfaceWord.toClosed g (SurfaceWord.twist i)
  have h1 (k : Fin g) : φ (.of (.inl k)) =
      if k = i then .of (.inl k) * .of (.inr k) else .of (.inl k) :=
    (congrArg QuotientGroup.mk (SurfaceWord.BasicSanity.twist_a i k)).trans (by split_ifs <;> rfl)
  have h2 (k : Fin g) : φ (.of (.inr k)) = .of (.inr k) :=
    congrArg QuotientGroup.mk (SurfaceWord.BasicSanity.twist_b i k)
  have h : χ.comp φ.toMonoidHom = χ := by
    refine PresentedGroup.ext fun x => ?_
    rcases x with k | k
    · refine (congrArg χ (h1 k)).trans ?_
      split_ifs with hk
      · rw [map_mul, hk, hb, mul_one]
      · rfl
    · exact congrArg χ (h2 k)
  refine ⟨DFunLike.congr_fun h, fun f => ?_⟩
  let A : χ.ker := ⟨_, ha⟩
  let B : χ.ker := ⟨_, hb⟩
  refine (representation_apply χ _ f (A * B⁻¹) A ?_).trans (map_sub f.1 (.ofMul A) (.ofMul B))
  exact (map_mul φ A.1 B.1⁻¹).trans (by rw [map_inv, h1, h2, if_pos rfl, mul_inv_cancel_right])

end Published2.PrymSanity
