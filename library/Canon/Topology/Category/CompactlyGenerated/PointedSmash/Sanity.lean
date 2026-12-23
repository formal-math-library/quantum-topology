import Canon.Topology.Category.CompactlyGenerated.PointedSmash

universe u

open CategoryTheory MonoidalCategory KTop Topology OnePoint

namespace KTopStar.Sanity

/-- Row (b₀): `(f ∧ g) [a, b] = [f a, g b]`, on the bare function. -/
theorem smashMapFun_mk {A A' B B' : Obj.{u}} (f : A ⟶ A') (g : B ⟶ B') (a : A.right)
    (b : B.right) : smashMapFun f g (smk a b) = smk (ap f.right a) (ap g.right b) := rfl

/-- Row (b₀): `α [[a, b], c] = [a, [b, c]]`, on the bare function. -/
theorem assocFun_mk {A B C : Obj.{u}} (a : A.right) (b : B.right) (c : C.right) :
    assocFun A B C (smk (smk a b) c) = smk a (smk b c) := rfl

/-- Row (b₀): `α⁻¹ [a, [b, c]] = [[a, b], c]`, on the bare function. -/
theorem assocInvFun_mk {A B C : Obj.{u}} (a : A.right) (b : B.right) (c : C.right) :
    assocInvFun A B C (smk a (smk b c)) = smk (smk a b) c := rfl

/-- Row (b₀): `λ [1, a] = a`, on the bare function. -/
theorem lunitFun_one {A : Obj.{u}} (a : A.right) : lunitFun A (smk s0one a) = a := rfl

/-- Row (b₀): `λ [∞, a] = a₀`, on the bare function. -/
theorem lunitFun_infty {A : Obj.{u}} (a : A.right) :
    lunitFun A (smk (base S0) a) = base A := rfl

/-- Row (b₀): `λ⁻¹ a = [1, a]`, on the bare function. -/
theorem lunitInvFun_apply {A : Obj.{u}} (a : A.right) : lunitInvFun A a = smk s0one a := rfl

/-- Row (b₀): `ρ [a, 1] = a`, on the bare function. -/
theorem runitFun_one {A : Obj.{u}} (a : A.right) : runitFun A (smk a s0one) = a := rfl

/-- Row (b₀): `ρ [a, ∞] = a₀`, on the bare function. -/
theorem runitFun_infty {A : Obj.{u}} (a : A.right) :
    runitFun A (smk a (base S0)) = base A := rfl

/-- Row (b₀): `ρ⁻¹ a = [a, 1]`, on the bare function. -/
theorem runitInvFun_apply {A : Obj.{u}} (a : A.right) : runitInvFun A a = smk a s0one := rfl

/-- Row (b₀): `β [a, b] = [b, a]`, on the bare function. -/
theorem braidFun_mk {A B : Obj.{u}} (a : A.right) (b : B.right) :
    braidFun A B (smk a b) = smk b a := rfl

/-- Row (t): the collapse `k(A × B) → A ∧ B` is a quotient map. True of any relation on any
space: it tests nothing of the wedge or of the k-product. It reads `Quot`'s own topology and holds
under the changed copy M4. -/
theorem isQuotientMap_smk (A B : Obj.{u}) :
    IsQuotientMap (Quot.mk (wedgeRel A B) : Pr A.right B.right → smashK A B) :=
  isQuotientMap_quot_mk

/-- Every set of `k(S⁰ × S⁰)` is open: it is the preimage of a set of the discrete
`OnePoint ∗ × OnePoint ∗` under a continuous map. -/
theorem isOpen_pr_S0 (s : Set (Pr S0.{u}.right S0.{u}.right)) : IsOpen s := by
  let χ : OnePoint PUnit.{u + 1} × OnePoint PUnit.{u + 1} → Pr S0.{u}.right S0.{u}.right :=
    fun p ↦ ofP (A := S0.{u}.right) (B := S0.{u}.right) (toK p.1) (toK p.2)
  have c := WithGeneratedByTopology.continuous_equiv (X := KTest.{u})
    (Y := OnePoint PUnit.{u + 1})
  have hψ : Continuous fun z : Pr S0.{u}.right S0.{u}.right ↦
      (fromK (T := OnePoint PUnit.{u + 1}) (fromP z).1,
        fromK (T := OnePoint PUnit.{u + 1}) (fromP z).2) :=
    (c.comp (pfst S0.{u}.right S0.{u}.right).hom.hom.continuous).prodMk
      (c.comp (psnd S0.{u}.right S0.{u}.right).hom.hom.continuous)
  exact (isOpen_discrete (χ ⁻¹' s)).preimage hψ

/-- Row (t), at the module's own topology: `S⁰ ∧ S⁰` is discrete, its topology being the
quotient of the discrete `k(S⁰ × S⁰)`. A coarser topology on the smash fails it. -/
theorem smash_S0_S0_discrete : DiscreteTopology (smashK S0.{u} S0.{u}) :=
  discreteTopology_iff_forall_isOpen.mpr fun W ↦ isOpen_pr_S0 (Quot.mk _ ⁻¹' W)

/-- Row (w): `S⁰` lies in the print's `T_*`. -/
theorem s0_mem_T : IsWH S0.{u} := isWH_S0

/-- A subset of `I` holding `1` and not `0` is not clopen (`I` is connected). -/
theorem not_isClopen_I (s : Set unitInterval) (h1 : (1 : unitInterval) ∈ s)
    (h0 : (0 : unitInterval) ∉ s) : ¬ IsClopen s := fun hs ↦ by
  rcases isClopen_iff.1 hs with he | hu
  · rw [he] at h1
    exact h1
  · rw [hu] at h0
    exact h0 trivial

/-- The Sierpiński k-space `k(Prop)` (`{True}` open), based at `False`. -/
abbrev Sier : Obj.{u} := ofPt (kify (ULift.{u} Prop)) (toK ⟨False⟩)

/-- Row (w): `IsWH` is not trivially true: the Sierpiński k-space is not weak Hausdorff. The
image `{True}` of a point would be closed; pulled back along `t ↦ (0 < t)` from `|Δ¹|` it gives
the clopen `(0, 1]` of the connected `I`. -/
theorem not_isWH_sier : ¬ IsWH Sier.{u} := fun h ↦ by
  have hc := h.isClosed_range (CompHaus.of PUnit.{u + 1})
    ⟨fun _ ↦ toK (T := ULift.{u} Prop) ⟨True⟩, continuous_const⟩
  have hop : IsOpen {t : ULift.{u} unitInterval | 0 < t.down} :=
    isOpen_lt continuous_const continuous_uliftDown
  have hg : Continuous fun t : Iobj.{u} ↦ toK (T := ULift.{u} Prop) ⟨0 < t.down⟩ :=
    continuous_toK_comp _ (continuous_uliftUp.comp (continuous_Prop.2 hop))
  have hset : (fun t : Iobj.{u} ↦ toK (T := ULift.{u} Prop) ⟨0 < t.down⟩) ⁻¹'
      Set.range (fun _ : CompHaus.of PUnit.{u + 1} ↦ toK (T := ULift.{u} Prop) ⟨True⟩) =
      {t : ULift.{u} unitInterval | 0 < t.down} := by
    ext t
    constructor
    · rintro ⟨_, hk⟩
      exact Eq.mp (congrArg (fun x ↦ (fromK (T := ULift.{u} Prop) x).down) hk) trivial
    · intro ht
      exact ⟨PUnit.unit, congrArg (fun p : Prop ↦ toK (T := ULift.{u} Prop) ⟨p⟩) (eq_true ht).symm⟩
  have hcl : IsClosed {t : ULift.{u} unitInterval | 0 < t.down} := hset ▸ hc.preimage hg
  exact not_isClopen_I {x | 0 < x} (zero_lt_one (α := ℝ)) (lt_irrefl (0 : unitInterval))
    ⟨hcl.preimage continuous_uliftUp, hop.preimage continuous_uliftUp⟩

/-- A reader of `S⁰ ∧ S⁰`: `[1, 1] ↦ 1`, the wedge `↦ ∞`. -/
def readS0 : smashK S0.{u} S0.{u} → OnePoint PUnit.{u + 1} :=
  smashLift (fun s t ↦ (fromK s).elim ∞ fun _ ↦ fromK t) ∞ (fun _ ↦ rfl)
    (fun s ↦ elim_same _ (fromK s))

/-- Row (d): `[1, 1] ≠ ∗` in `S⁰ ∧ S⁰`. -/
theorem s0_smash_ne : smk s0one.{u} s0one.{u} ≠ base (smash S0.{u} S0.{u}) :=
  fun h ↦ coe_ne_infty (PUnit.unit : PUnit.{u + 1}) (congrArg readS0 h)

/-- The discrete three-point based space `{∗ = 0, x = 1, y = 2}`. -/
abbrev A3 : Obj.{u} := ofPt (kify (ULift.{u} (Fin 3))) (toK ⟨0⟩)

/-- The point `i` of `A3`. -/
abbrev pt3 (i : Fin 3) : A3.{u}.right := toK (T := ULift.{u} (Fin 3)) ⟨i⟩

/-- A based self-map of `A3` from one of `Fin 3` fixing `0`. -/
def a3map (h : Fin 3 → Fin 3) (h0 : h 0 = 0) : A3.{u} ⟶ A3.{u} :=
  bmk (fun x ↦ pt3 (h (fromK (T := ULift.{u} (Fin 3)) x).down))
    (continuous_toK_comp (T := ULift.{u} (Fin 3))
      (fun x : A3.{u}.right ↦ (⟨h (fromK (T := ULift.{u} (Fin 3)) x).down⟩ : ULift.{u} (Fin 3)))
      ((continuous_of_discreteTopology
        (f := fun i : ULift.{u} (Fin 3) ↦ (⟨h i.down⟩ : ULift.{u} (Fin 3)))).comp
          WithGeneratedByTopology.continuous_equiv))
    (congrArg pt3 h0)

/-- A reader of `A3 ∧ A3`: `[a, b] ↦ a` off the wedge, `0` on it. -/
def readA3 : smashK A3.{u} A3.{u} → ULift.{u} (Fin 3) :=
  smashLift (fun a b ↦ if (fromK b).down = 0 then ⟨0⟩ else fromK a) ⟨0⟩
    (fun _ ↦ by split <;> rfl) (fun _ ↦ if_pos rfl)

/-- Row (e): `β [x, y] = [y, x] ≠ [x, y]`. -/
theorem braid_ne : braidFun A3.{u} A3.{u} (smk (pt3 1) (pt3 2)) ≠ smk (pt3 1) (pt3 2) :=
  fun h ↦ absurd (congrArg readA3 h) (by decide)

/-- Row (e): with `f = 𝟙`, `g` collapsing `y` to `∗`: `f ∧ g ≠ g ∧ f` (at `[y, x]`). -/
theorem smashMap_ne :
    smashMapFun (𝟙 A3.{u}) (a3map ![0, 1, 0] rfl) ≠ smashMapFun (a3map ![0, 1, 0] rfl) (𝟙 _) :=
  fun h ↦ absurd (congrArg readA3 (congrFun h (smk (pt3 2) (pt3 1)))) (by decide)

/-- The zero object `(Pt, 𝟙)`. -/
abbrev zero : Obj.{u} := Under.mk (𝟙 Pt.{u})

/-- Row (f): `A ∧ ∗` has one point. -/
theorem smash_zero_subsingleton (A : Obj.{u}) : Subsingleton (smashK A zero.{u}) :=
  ⟨fun x y ↦ by
    induction x using Quot.ind with
    | mk x => induction y using Quot.ind with
      | mk y => exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩⟩

/-- Row (f), restored: `∗ ∧ A` has one point. -/
theorem smash_zero_left_subsingleton (A : Obj.{u}) : Subsingleton (smashK zero.{u} A) :=
  ⟨fun x y ↦ by
    induction x using Quot.ind with
    | mk x => induction y using Quot.ind with
      | mk y => exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩

/-- Row (f): `F_*(∗, C)` has one point. -/
theorem fStar_zero_subsingleton (C : Obj.{u}) : Subsingleton (FStarK zero.{u} C) :=
  ⟨fun v w ↦ (WithGeneratedByTopology.equiv (X := KTest.{u})).injective (Subtype.ext
    (map_ext fun _ ↦ (fromK v).2.trans (fromK w).2.symm))⟩

/-- Inhabitant of `InW`: the point `(a₀, b)` lies in the wedge. -/
theorem inW_base_left (A B : Obj.{u}) (b : B.right) : InW A B (ofP (base A) b) := Or.inl rfl

/-- Inhabitant of `wedgeRel`: `(a₀, b)` and `(a, b₀)` are related, both lying in the wedge. -/
theorem wedgeRel_base (A B : Obj.{u}) (a : A.right) (b : B.right) :
    wedgeRel A B (ofP (base A) b) (ofP a (base B)) :=
  ⟨Or.inl rfl, Or.inr rfl⟩

end KTopStar.Sanity

