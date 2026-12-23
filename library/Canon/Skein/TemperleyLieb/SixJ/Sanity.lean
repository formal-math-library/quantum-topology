import Canon.Skein.TemperleyLieb.SixJ

noncomputable section

open Spider TensorProduct LinearSpiderData

namespace LinearSpiderData.TetrahedronSanity

/-- The trivial star on strand words `Multiplicative ℕ`. -/
instance : StarMul (Multiplicative ℕ) := starMulOfComm

/-- The scalar spider data: all web spaces `ℤ`, join `*`, bare strand `1`, rotation and stitch the
identity. -/
abbrev scalarSpider : LinearSpiderData (Multiplicative ℕ) ℤ where
  W _ := ModuleCat.of ℤ ℤ
  bare _ := (1 : ℤ)
  join _ _ := LinearMap.mul ℤ ℤ
  rotate _ _ := LinearMap.id
  stitch _ _ := LinearMap.id

/-- The length weighting. -/
abbrev len : Multiplicative ℕ → ℕ := Multiplicative.toAdd

/-- The one-strand word. -/
abbrev ePos : Multiplicative ℕ := Multiplicative.ofAdd 1

/-- The internal clasp `1` of a type with no strictly lower word. -/
def unitClasp (wt : Multiplicative ℕ → ℕ) (s : Multiplicative ℕ) (hs : ∀ t, ¬ wt t < wt s) :
    scalarSpider.InternalClasp wt s where
  val := (1 : ℤ)
  compose_self := mul_one (1 : ℤ)
  compose_eq_zero t ht _ := absurd ht (hs t)
  sub_idWeb_mem := by
    convert Submodule.zero_mem _ using 1
    exact sub_self (1 : ℤ)

/-- The internal clasp `0` of a word of positive length. -/
def zeroClasp (s : Multiplicative ℕ) (hs : 0 < Multiplicative.toAdd s) :
    scalarSpider.InternalClasp len s where
  val := (0 : ℤ)
  compose_self := mul_zero (0 : ℤ)
  compose_eq_zero _ _ x := zero_mul (x : ℤ)
  sub_idWeb_mem := Submodule.subset_span
    ⟨1, hs, (-1 : ℤ), (1 : ℤ), by show (0 : ℤ) - 1 = -1 * 1; norm_num⟩

/-- The empty clasp for `len`. -/
abbrev u₁ : scalarSpider.InternalClasp len 1 := unitClasp len 1 fun _ => Nat.not_lt_zero _

/-- The zero clasp on the one-strand word. -/
abbrev zPos : scalarSpider.InternalClasp len ePos := zeroClasp ePos Nat.one_pos

/-- In the scalar model the tetrahedron symbol is the product of the four vertex webs and the six
internal clasps, `w₁ P₁₄ w₄ · P₄₂ P₄₃ P₁₃ P₁₂ · w₃ P₃₂ w₂`: every web and every clasp occurs once.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
theorem tetrahedronSymbol_scalar {wt : Multiplicative ℕ → ℕ} {a b c d e f : Multiplicative ℕ}
    (Pa : scalarSpider.InternalClasp wt a) (Pb : scalarSpider.InternalClasp wt b)
    (Pc : scalarSpider.InternalClasp wt c) (Pd : scalarSpider.InternalClasp wt d)
    (Pe : scalarSpider.InternalClasp wt e) (Pf : scalarSpider.InternalClasp wt f)
    (x y z t : ℤ) :
    scalarSpider.tetrahedronSymbol wt Pa Pb Pc Pd Pe Pf x y z t =
      x * (Pe.val : ℤ) * t * (Pd.val : ℤ) * (Pc.val : ℤ) * (Pb.val : ℤ) * (Pa.val : ℤ) *
        (z * (Pf.val : ℤ) * y) := by
  have h₁ : (scalarSpider.sixJGlueLeft wt a b c d Pe x t : ℤ) = x * (Pe.val : ℤ) * t := rfl
  have h₂ : (scalarSpider.claspedGlue wt Pf (star c * star b) (star a * star d) z y : ℤ) =
      z * (Pf.val : ℤ) * y := rfl
  have h₃ : ∀ X : ℤ, (scalarSpider.claspFour wt Pa Pb Pc Pd X : ℤ) =
      X * (Pd.val : ℤ) * (Pc.val : ℤ) * (Pb.val : ℤ) * (Pa.val : ℤ) := fun _ => rfl
  have h₄ : scalarSpider.tetrahedronSymbol wt Pa Pb Pc Pd Pe Pf x y z t =
      (scalarSpider.claspFour wt Pa Pb Pc Pd (scalarSpider.sixJGlueLeft wt a b c d Pe x t) : ℤ) *
        (scalarSpider.claspedGlue wt Pf (star c * star b) (star a * star d) z y : ℤ) := rfl
  rw [h₄, h₁, h₂, h₃]

/-- With all six clasps empty the tetrahedron is four closed webs: its symbol is the product
`w₁ w₂ w₃ w₄`.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
theorem tetrahedronSymbol_empty_clasps (x y z t : ℤ) :
    scalarSpider.tetrahedronSymbol len u₁ u₁ u₁ u₁ u₁ u₁ x y z t = x * y * z * t := by
  simp only [tetrahedronSymbol_scalar, u₁, unitClasp]
  ring

/-- A zero internal clasp on any one of the six edges (the others empty) makes the tetrahedron
symbol zero: there is a clasp on every edge.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
theorem tetrahedronSymbol_zero_clasp (x y z t : ℤ) :
    scalarSpider.tetrahedronSymbol len zPos u₁ u₁ u₁ u₁ u₁ x y z t = 0 ∧
    scalarSpider.tetrahedronSymbol len u₁ zPos u₁ u₁ u₁ u₁ x y z t = 0 ∧
    scalarSpider.tetrahedronSymbol len u₁ u₁ zPos u₁ u₁ u₁ x y z t = 0 ∧
    scalarSpider.tetrahedronSymbol len u₁ u₁ u₁ zPos u₁ u₁ x y z t = 0 ∧
    scalarSpider.tetrahedronSymbol len u₁ u₁ u₁ u₁ zPos u₁ x y z t = 0 ∧
    scalarSpider.tetrahedronSymbol len u₁ u₁ u₁ u₁ u₁ zPos x y z t = 0 := by
  simp only [tetrahedronSymbol_scalar, u₁, zPos, unitClasp, zeroClasp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The first identification of §8.2, gluing along an internal clasp of positive length, descends
to clasped web spaces, although the glued clasp's kernel is everything (without the clasp the
gluing `x ⊗ y ↦ x y` would not descend).
Catalogue: qt-def-quantum-6j-symbol-5. -/
theorem sixJGlueLeft_descends_zeroClasp :
    scalarSpider.GluingDescends len (ClaspSeq.ofTypes [1, 1, ePos])
      (ClaspSeq.ofTypes [1, 1, star ePos]) (ClaspSeq.ofTypes [1, 1, 1, 1])
      (scalarSpider.sixJGlueLeft len 1 1 1 1 zPos) := by
  refine And.intro (fun x _ => ?_) (fun y _ => ?_)
  · refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
    show Submodule.mkQ _ ((x : ℤ) * 0 * (w : ℤ)) = 0
    simp only [mul_zero, zero_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_zero]
  · refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
    show Submodule.mkQ _ ((w : ℤ) * 0 * (y : ℤ)) = 0
    simp only [mul_zero, zero_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_zero]

/-- The second identification of §8.2, gluing along an internal clasp of positive length and
rotating, descends to clasped web spaces, although the glued clasp's kernel is everything.
Catalogue: qt-def-quantum-6j-symbol-5. -/
theorem sixJGlueRight_descends_zeroClasp :
    scalarSpider.GluingDescends len (ClaspSeq.ofTypes [1, 1, ePos])
      (ClaspSeq.ofTypes [1, 1, star ePos]) (ClaspSeq.ofTypes [1, 1, 1, 1])
      (scalarSpider.sixJGlueRight len 1 1 1 1 zPos) := by
  refine And.intro (fun x _ => ?_) (fun y _ => ?_)
  · refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
    show Submodule.mkQ _ ((x : ℤ) * 0 * (w : ℤ)) = 0
    simp only [mul_zero, zero_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_zero]
  · refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
    show Submodule.mkQ _ ((w : ℤ) * 0 * (y : ℤ)) = 0
    simp only [mul_zero, zero_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_zero]

/-- With the length weighting, a sequence of empty clasps has zero clasp kernel: every word is at
least as long as the empty word. -/
theorem claspKernel_len_eq_bot {l : List (Multiplicative ℕ)} (hl : ∀ s ∈ l, s = 1) :
    scalarSpider.claspKernel len (ClaspSeq.ofTypes l) = ⊥ := by
  refine (Submodule.span_eq_bot).2 ?_
  rintro x ⟨A, B, c, h, y, ⟨t, ht, _⟩, _⟩
  have hc : Clasp.mk c.type ∈ l.map Clasp.mk := by
    have h' : FreeMonoid.toList A ++ [Clasp.mk c.type] ++ FreeMonoid.toList B =
        l.map Clasp.mk := congrArg (FreeMonoid.toList (α := Clasp (Multiplicative ℕ))) h
    rw [← h']
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  obtain ⟨s, hs, hcs⟩ := List.mem_map.1 hc
  have h1 : c.type = 1 := by rw [← hl s hs]; exact (congrArg Clasp.type hcs).symm
  rw [h1] at ht
  exact (ht (Nat.zero_le _)).elim

/-- The clasp kernel of `[1][1][1]` is zero. -/
theorem claspKernel_empty₃ : scalarSpider.claspKernel len (ClaspSeq.ofTypes [1, 1, 1]) = ⊥ :=
  claspKernel_len_eq_bot fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hs; exact hs

/-- The clasp kernel of `[1][1][1*]` is zero. -/
theorem claspKernel_empty₃' :
    scalarSpider.claspKernel len (ClaspSeq.ofTypes [1, 1, star 1]) = ⊥ :=
  claspKernel_len_eq_bot fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, star_one, or_self] at hs; exact hs

/-- The clasp kernel of `[1][1][1][1]` is zero. -/
theorem claspKernel_empty₄ : scalarSpider.claspKernel len (ClaspSeq.ofTypes [1, 1, 1, 1]) = ⊥ :=
  claspKernel_len_eq_bot fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hs; exact hs

/-- The first gluing along the empty clasp descends to clasped web spaces: the hypothesis `he`
of the 6j symbol holds in this instance. -/
theorem sixJGlueLeft_descends_emptyClasp :
    scalarSpider.GluingDescends len (ClaspSeq.ofTypes [1, 1, 1])
      (ClaspSeq.ofTypes [1, 1, star 1]) (ClaspSeq.ofTypes [1, 1, 1, 1])
      (scalarSpider.sixJGlueLeft len 1 1 1 1 u₁) :=
  ⟨claspKernel_empty₃.trans_le bot_le, claspKernel_empty₃'.trans_le bot_le⟩

/-- The second gluing along the empty clasp descends to clasped web spaces: the hypothesis `hf`
of the 6j symbol holds in this instance. -/
theorem sixJGlueRight_descends_emptyClasp :
    scalarSpider.GluingDescends len (ClaspSeq.ofTypes [1, 1, 1])
      (ClaspSeq.ofTypes [1, 1, star 1]) (ClaspSeq.ofTypes [1, 1, 1, 1])
      (scalarSpider.sixJGlueRight len 1 1 1 1 u₁) :=
  ⟨claspKernel_empty₃.trans_le bot_le, claspKernel_empty₃'.trans_le bot_le⟩

/-- The clasped web space `W([1][1][1])`. -/
abbrev Q₃ := scalarSpider.ClaspedWebSpace len (ClaspSeq.ofTypes [1, 1, 1])

/-- The clasped web space `W([1][1][1*])`. -/
abbrev Q₃' := scalarSpider.ClaspedWebSpace len (ClaspSeq.ofTypes [1, 1, star 1])

/-- The clasped web space `W([1][1][1][1])`. -/
abbrev Q₄ := scalarSpider.ClaspedWebSpace len (ClaspSeq.ofTypes [1, 1, 1, 1])

/-- The second identification `Ψ₂` with one summand and the empty clasp sends `x ⊗ y` to `x y`. -/
theorem sixJGlueRight_lift_apply (x y : ℤ) :
    DirectSum.toModule ℤ Unit _
        (fun _ => TensorProduct.lift sixJGlueRight_descends_emptyClasp.lift)
      (DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') ()
        (Submodule.Quotient.mk (x : scalarSpider.W _) ⊗ₜ
          Submodule.Quotient.mk (y : scalarSpider.W _))) =
      (Submodule.Quotient.mk ((x * y : ℤ) : scalarSpider.W _) : Q₄) := by
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  show x * 1 * y = x * y
  rw [mul_one]

/-- The inverse `z ↦ 1 ⊗ z` of the second identification with one summand. -/
def sixJGlueRightInv : Q₄ →ₗ[ℤ] DirectSum Unit fun _ => Q₃ ⊗[ℤ] Q₃' :=
  DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') () ∘ₗ
    TensorProduct.mk ℤ Q₃ Q₃' (Submodule.Quotient.mk (1 : ℤ)) ∘ₗ
    Submodule.mkQ _ ∘ₗ (Submodule.quotEquivOfEqBot _ claspKernel_empty₄).toLinearMap

/-- The second identification with one summand and the empty clasp is bijective: the hypothesis
`hbij` of the 6j symbol holds in this instance. -/
theorem sixJGlueRight_bijective_emptyClasp : Function.Bijective
    (DirectSum.toModule ℤ Unit _
      fun (_ : Unit) => TensorProduct.lift sixJGlueRight_descends_emptyClasp.lift) := by
  refine Function.bijective_iff_has_inverse.2 ⟨sixJGlueRightInv, fun v => ?_, fun q => ?_⟩
  · induction v using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of i t =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul q₁ q₂ =>
        induction q₁ using Submodule.Quotient.induction_on with | _ x =>
        induction q₂ using Submodule.Quotient.induction_on with | _ y =>
        erw [sixJGlueRight_lift_apply x y]
        show DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') ()
          (Submodule.Quotient.mk (1 : ℤ) ⊗ₜ Submodule.Quotient.mk (x * y : ℤ)) =
          DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') ()
          (Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y)
        congr 1
        have hx : (Submodule.Quotient.mk x : Q₃) = x • Submodule.Quotient.mk (1 : ℤ) := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        have hy : (Submodule.Quotient.mk (x * y : ℤ) : Q₃') = x • Submodule.Quotient.mk y := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
        rw [hx, hy, TensorProduct.smul_tmul]
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · induction q using Submodule.Quotient.induction_on with | _ z =>
    show DirectSum.toModule ℤ Unit _
        (fun _ => TensorProduct.lift sixJGlueRight_descends_emptyClasp.lift)
      (DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') ()
        (Submodule.Quotient.mk ((1 : ℤ) : scalarSpider.W _) ⊗ₜ
          Submodule.Quotient.mk (z : scalarSpider.W _))) = _
    rw [sixJGlueRight_lift_apply 1 z]
    congr 1
    exact one_mul z

/-- Value check: with one summand on each side and all six clasps empty, the 6j symbol sends
`x ⊗ y` to `1 ⊗ x y`. The hypotheses `he`, `hf`, `hbij` are proved for this instance.
Catalogue: qt-def-quantum-6j-symbol-5. -/
theorem sixJSymbol_scalar_value (x y : ℤ) :
    scalarSpider.sixJSymbol len 1 1 1 1 (fun _ : Unit => 1) (fun _ : Unit => 1)
      (fun _ => u₁) (fun _ => u₁) (fun _ => sixJGlueLeft_descends_emptyClasp)
      (fun _ => sixJGlueRight_descends_emptyClasp) sixJGlueRight_bijective_emptyClasp
      (DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') ()
        (Submodule.Quotient.mk (x : scalarSpider.W _) ⊗ₜ
          Submodule.Quotient.mk (y : scalarSpider.W _))) =
      DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') ()
        (Submodule.Quotient.mk ((1 : ℤ) : scalarSpider.W _) ⊗ₜ
          Submodule.Quotient.mk ((x * y : ℤ) : scalarSpider.W _)) := by
  apply sixJGlueRight_bijective_emptyClasp.1
  rw [sixJGlueRight_lift_apply 1 (x * y)]
  show LinearEquiv.ofBijective _ sixJGlueRight_bijective_emptyClasp
    ((LinearEquiv.ofBijective _ sixJGlueRight_bijective_emptyClasp).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  show x * 1 * y = 1 * (x * y)
  rw [mul_one, one_mul]

/-- With two summands `c₁₄ ∈ {true, false}` on the first side, one summand on the second and all
clasps empty, the 6j symbol sends `x ⊗ y` in the first summand plus `z ⊗ w` in the second to
`1 ⊗ (x y + z w)`: it is `Ψ₂⁻¹ ∘ Ψ₁`, which is not zero, and not `Ψ₁⁻¹ ∘ Ψ₂`, which does not
exist here (`Ψ₁` is not injective).
Catalogue: qt-def-quantum-6j-symbol-5. -/
theorem sixJSymbol_scalar_two_summands (x y z w : ℤ) :
    scalarSpider.sixJSymbol len 1 1 1 1 (fun _ : Bool => 1) (fun _ : Unit => 1)
      (fun _ => u₁) (fun _ => u₁) (fun _ => sixJGlueLeft_descends_emptyClasp)
      (fun _ => sixJGlueRight_descends_emptyClasp) sixJGlueRight_bijective_emptyClasp
      (DirectSum.lof ℤ Bool (fun _ => Q₃ ⊗[ℤ] Q₃') true
          (Submodule.Quotient.mk (x : scalarSpider.W _) ⊗ₜ
            Submodule.Quotient.mk (y : scalarSpider.W _)) +
        DirectSum.lof ℤ Bool (fun _ => Q₃ ⊗[ℤ] Q₃') false
          (Submodule.Quotient.mk (z : scalarSpider.W _) ⊗ₜ
            Submodule.Quotient.mk (w : scalarSpider.W _))) =
      DirectSum.lof ℤ Unit (fun _ => Q₃ ⊗[ℤ] Q₃') ()
        (Submodule.Quotient.mk ((1 : ℤ) : scalarSpider.W _) ⊗ₜ
          Submodule.Quotient.mk ((x * y + z * w : ℤ) : scalarSpider.W _)) := by
  apply sixJGlueRight_bijective_emptyClasp.1
  rw [sixJGlueRight_lift_apply 1 (x * y + z * w)]
  show LinearEquiv.ofBijective _ sixJGlueRight_bijective_emptyClasp
    ((LinearEquiv.ofBijective _ sixJGlueRight_bijective_emptyClasp).symm _) = _
  rw [LinearEquiv.apply_symm_apply, map_add]
  erw [DirectSum.toModule_lof, DirectSum.toModule_lof, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul]
  show Submodule.Quotient.mk _ + Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  congr 1
  show x * 1 * y + z * 1 * w = 1 * (x * y + z * w)
  rw [mul_one, mul_one, one_mul]

end LinearSpiderData.TetrahedronSanity
