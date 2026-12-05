/-!
# Exact Stabilization by Additive GKLS Control Is Impossible at a Leaky Boundary (v2)

Standalone zero-Mathlib Lean 4.36.0 formalization accompanying:
  Lluis Eriksson, "Exact Stabilization by Additive GKLS Control Is Impossible at a
  Leaky Boundary: Order-Optimal Accuracy-Rate Bounds and an SSH Control Horizon"
  (AIRR.SCIENCE record ARR-2026-4GJP1XS78A95XS6H, Version 2).

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
Formalizes over exact Gaussian rationals `QComplex = ℚ[i]` in arbitrary finite dimension `n`:
  1. Exact trace cyclicity, matrix associativity, and Hilbert-Schmidt norm identity.
  2. Lemma 2.1 (exact jump formula and nonnegativity of outward support flow).
  3. Theorem 2.2 (exact additive GKLS no-cancellation & non-stationarity).
  4. Remark 2.3 & Proposition 5.2 (arbitrary Hamiltonian control has zero outward flow).
  5. Corollary 2.4 (exact code-space invariance cannot be repaired additively).
  6. Theorem 2.5 (ancilla-assisted exact no-cancellation for arbitrary finite `n` and `m`).
  7. Theorem 3.2 & Corollaries 3.3-3.4 (stationary corridor, dynamic contradiction, escape time).
  8. Lemma 4.1 (exact GKLS jump representation of the global replacement reset generator).
  9. Proposition 5.1 (exact two-state stationary error and limit law).
 10. Proposition 7.1 & Theorems 7.4-7.5 (exact SSH normalization, sum rules, and threshold).
-/

namespace GKLSLeakyManifoldV2

/-! ## Section 1: Exact Gaussian Rationals `QComplex` -/

structure QComplex where
  re : Rat
  im : Rat
deriving DecidableEq, Repr

namespace QComplex

def zero : QComplex := ⟨0, 0⟩
def one : QComplex := ⟨1, 0⟩
def I : QComplex := ⟨0, 1⟩
def negI : QComplex := ⟨0, -1⟩
def ofRat (r : Rat) : QComplex := ⟨r, 0⟩

def add (a b : QComplex) : QComplex := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : QComplex) : QComplex := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : QComplex) : QComplex := ⟨-a.re, -a.im⟩
def mul (a b : QComplex) : QComplex :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : QComplex) : QComplex := ⟨a.re, -a.im⟩
def smulRat (r : Rat) (a : QComplex) : QComplex := ⟨r * a.re, r * a.im⟩
def normSq (a : QComplex) : Rat := a.re * a.re + a.im * a.im

instance : Zero QComplex := ⟨zero⟩
instance : One QComplex := ⟨one⟩
instance : Add QComplex := ⟨add⟩
instance : Sub QComplex := ⟨sub⟩
instance : Neg QComplex := ⟨neg⟩
instance : Mul QComplex := ⟨mul⟩

@[ext] theorem ext {a b : QComplex} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

@[simp] theorem zero_re : (0 : QComplex).re = 0 := rfl
@[simp] theorem zero_im : (0 : QComplex).im = 0 := rfl
@[simp] theorem one_re : (1 : QComplex).re = 1 := rfl
@[simp] theorem one_im : (1 : QComplex).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl
@[simp] theorem negI_re : negI.re = 0 := rfl
@[simp] theorem negI_im : negI.im = -1 := rfl
@[simp] theorem ofRat_re (r : Rat) : (ofRat r).re = r := rfl
@[simp] theorem ofRat_im (r : Rat) : (ofRat r).im = 0 := rfl
@[simp] theorem add_re (a b : QComplex) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : QComplex) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : QComplex) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : QComplex) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : QComplex) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : QComplex) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : QComplex) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : QComplex) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : QComplex) : (conj a).re = a.re := rfl
@[simp] theorem conj_im (a : QComplex) : (conj a).im = -a.im := rfl
@[simp] theorem smulRat_re (r : Rat) (a : QComplex) : (smulRat r a).re = r * a.re := rfl
@[simp] theorem smulRat_im (r : Rat) (a : QComplex) : (smulRat r a).im = r * a.im := rfl

theorem add_comm (a b : QComplex) : a + b = b + a := by ext <;> simp <;> grind
theorem add_assoc (a b c : QComplex) : (a + b) + c = a + (b + c) := by ext <;> simp <;> grind
theorem zero_add (a : QComplex) : (0 : QComplex) + a = a := by ext <;> simp <;> grind
theorem add_zero (a : QComplex) : a + (0 : QComplex) = a := by ext <;> simp <;> grind
theorem sub_eq_add_neg (a b : QComplex) : a - b = a + (-b) := by ext <;> simp <;> grind
theorem add_neg_self (a : QComplex) : a + (-a) = 0 := by ext <;> simp <;> grind
theorem mul_comm (a b : QComplex) : a * b = b * a := by ext <;> simp <;> grind
theorem mul_assoc (a b c : QComplex) : (a * b) * c = a * (b * c) := by ext <;> simp <;> grind
theorem mul_add (a b c : QComplex) : a * (b + c) = a * b + a * c := by ext <;> simp <;> grind
theorem add_mul (a b c : QComplex) : (a + b) * c = a * c + b * c := by ext <;> simp <;> grind
theorem zero_mul (a : QComplex) : (0 : QComplex) * a = 0 := by ext <;> simp <;> grind
theorem mul_zero (a : QComplex) : a * (0 : QComplex) = 0 := by ext <;> simp <;> grind
theorem one_mul (a : QComplex) : (1 : QComplex) * a = a := by ext <;> simp <;> grind
theorem mul_one (a : QComplex) : a * (1 : QComplex) = a := by ext <;> simp <;> grind
theorem neg_mul (a b : QComplex) : (-a) * b = -(a * b) := by ext <;> simp <;> grind
theorem mul_neg (a b : QComplex) : a * (-b) = -(a * b) := by ext <;> simp <;> grind
theorem conj_zero : conj 0 = 0 := by ext <;> simp
theorem conj_one : conj 1 = 1 := by ext <;> simp
theorem conj_add (a b : QComplex) : conj (a + b) = conj a + conj b := by ext <;> simp <;> grind
theorem conj_mul (a b : QComplex) : conj (a * b) = conj a * conj b := by ext <;> simp <;> grind
theorem conj_conj (a : QComplex) : conj (conj a) = a := by ext <;> simp

theorem mul_conj (a : QComplex) : a * conj a = ofRat (normSq a) := by
  ext <;> simp [normSq] <;> grind

theorem conj_mul_self (a : QComplex) : conj a * a = ofRat (normSq a) := by
  rw [mul_comm, mul_conj]

theorem sq_nonneg_rat (r : Rat) : (0 : Rat) ≤ r * r := by
  by_cases h : (0 : Rat) ≤ r
  · exact Rat.mul_nonneg h h
  · have h2 : (0 : Rat) ≤ -r := by grind
    have h3 : (0 : Rat) ≤ (-r) * (-r) := Rat.mul_nonneg h2 h2
    have h4 : (-r) * (-r) = r * r := by grind
    rw [← h4]; exact h3

theorem normSq_nonneg (a : QComplex) : (0 : Rat) ≤ normSq a :=
  Rat.add_nonneg (sq_nonneg_rat a.re) (sq_nonneg_rat a.im)

theorem normSq_eq_zero_iff (a : QComplex) : normSq a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hre : (0 : Rat) ≤ a.re * a.re := sq_nonneg_rat a.re
    have him : (0 : Rat) ≤ a.im * a.im := sq_nonneg_rat a.im
    have h1 : a.re * a.re = 0 := by simp [normSq] at h; grind
    have h2 : a.im * a.im = 0 := by simp [normSq] at h; grind
    have hr0 : a.re = 0 := by
      by_cases hr : a.re = 0
      · exact hr
      · exfalso
        have hinv : a.re * a.re⁻¹ = 1 := Rat.mul_inv_cancel a.re hr
        have hmul : (a.re * a.re) * a.re⁻¹ = 0 := by rw [h1]; simp
        have hmul2 : (a.re * a.re) * a.re⁻¹ = a.re := by
          rw [Rat.mul_assoc, hinv, Rat.mul_one]
        rw [hmul2] at hmul
        exact hr hmul
    have hi0 : a.im = 0 := by
      by_cases hi : a.im = 0
      · exact hi
      · exfalso
        have hinv : a.im * a.im⁻¹ = 1 := Rat.mul_inv_cancel a.im hi
        have hmul : (a.im * a.im) * a.im⁻¹ = 0 := by rw [h2]; simp
        have hmul2 : (a.im * a.im) * a.im⁻¹ = a.im := by
          rw [Rat.mul_assoc, hinv, Rat.mul_one]
        rw [hmul2] at hmul
        exact hi hmul
    ext <;> simp [hr0, hi0]
  · intro h
    subst h
    simp [normSq] <;> grind

theorem normSq_pos_of_ne_zero {a : QComplex} (ha : a ≠ 0) : (0 : Rat) < normSq a := by
  have hge := normSq_nonneg a
  have hne : normSq a ≠ 0 := fun hz => ha ((normSq_eq_zero_iff a).mp hz)
  grind

end QComplex

/-! ## Section 2: Finite Sums over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → QComplex) → QComplex
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

def sumFinRat : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFinRat n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : QComplex)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih, QComplex.add_zero]

theorem sumFin_congr {n : Nat} {f g : Fin n → QComplex} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add (n : Nat) (f g : Fin n → QComplex) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, QComplex.add_zero]
  | succ n ih =>
    simp [sumFin, ih]
    rw [QComplex.add_assoc, QComplex.add_assoc]
    congr 1
    rw [← QComplex.add_assoc, QComplex.add_comm (sumFin n (fun i => g i.castSucc)) (f (Fin.last n)),
        QComplex.add_assoc, QComplex.add_comm (f (Fin.last n))]

theorem sumFin_neg (n : Nat) (f : Fin n → QComplex) :
    sumFin n (fun i => -f i) = -(sumFin n f) := by
  induction n with
  | zero => ext <;> simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    ext <;> simp <;> grind

theorem sumFin_sub (n : Nat) (f g : Fin n → QComplex) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  have h1 : sumFin n (fun i => f i - g i) = sumFin n (fun i => f i + (-g i)) :=
    sumFin_congr (fun i => QComplex.sub_eq_add_neg (f i) (g i))
  rw [h1, sumFin_add, sumFin_neg, ← QComplex.sub_eq_add_neg]

theorem sumFin_mul_left (n : Nat) (c : QComplex) (f : Fin n → QComplex) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin, QComplex.mul_zero]
  | succ n ih => simp [sumFin, ih, QComplex.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Fin n → QComplex) (c : QComplex) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin, QComplex.zero_mul]
  | succ n ih => simp [sumFin, ih, QComplex.add_mul]

theorem sumFin_comm (n m : Nat) (f : Fin n → Fin m → QComplex) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp [sumFin]
    exact (sumFin_zero m).symm
  | succ n ih =>
    simp [sumFin, ih]
    rw [← sumFin_add]

theorem sumFin_ofRat (n : Nat) (f : Fin n → Rat) :
    sumFin n (fun i => QComplex.ofRat (f i)) = QComplex.ofRat (sumFinRat n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, sumFinRat, ih]
    ext <;> simp <;> grind

theorem sumFinRat_nonneg (n : Nat) (f : Fin n → Rat) (hf : ∀ i, (0 : Rat) ≤ f i) :
    (0 : Rat) ≤ sumFinRat n f := by
  induction n with
  | zero => simp [sumFinRat]
  | succ n ih =>
    simp only [sumFinRat]
    exact Rat.add_nonneg (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem sumFinRat_pos_of_exists (n : Nat) (f : Fin n → Rat)
    (hf : ∀ i, (0 : Rat) ≤ f i) (i0 : Fin n) (hpos : (0 : Rat) < f i0) :
    (0 : Rat) < sumFinRat n f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [sumFinRat]
    by_cases hlast : i0 = Fin.last n
    · subst hlast
      have h0 : (0 : Rat) ≤ sumFinRat n (fun i => f i.castSucc) :=
        sumFinRat_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc)
      grind
    · have hlt : i0.val < n := by
        have h1 := i0.isLt
        have h2 : i0.val ≠ n := fun heq => hlast (Fin.ext heq)
        omega
      let j : Fin n := ⟨i0.val, hlt⟩
      have hjeq : j.castSucc = i0 := Fin.ext rfl
      have hpos' : (0 : Rat) < f j.castSucc := by rw [hjeq]; exact hpos
      have hsum : (0 : Rat) < sumFinRat n (fun i => f i.castSucc) :=
        ih (fun i => f i.castSucc) (fun i => hf i.castSucc) j hpos'
      have htail : (0 : Rat) ≤ f (Fin.last n) := hf (Fin.last n)
      grind

theorem sumFin_single (n : Nat) (k : Fin n) (v : QComplex) :
    sumFin n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hlast : k = Fin.last n
    · subst hlast
      have hzero : sumFin n (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro h
            have hv : i.val = n := congrArg Fin.val h
            omega
          simp [hne]
      rw [hzero, QComplex.zero_add]
      simp
    · have hlt : k.val < n := by
        have h1 := k.isLt
        have h2 : k.val ≠ n := fun heq => hlast (Fin.ext heq)
        omega
      let j : Fin n := ⟨k.val, hlt⟩
      have hjeq : j.castSucc = k := Fin.ext rfl
      have hne_last : Fin.last n ≠ k := fun h => hlast h.symm
      simp only [hne_last, ite_false, QComplex.add_zero]
      rw [sumFin_congr (g := fun i : Fin n => if i = j then v else 0)]
      · exact ih j
      · intro i
        by_cases hij : i = j
        · subst hij; simp [hjeq]
        · have hne : i.castSucc ≠ k := by
            intro h
            apply hij
            apply Fin.ext
            have hv := congrArg Fin.val h
            simpa [j] using hv
          simp [hij, hne]

/-! ### Sum reindexing for Kronecker product `Fin (n * m)` -/

def prodIdx {n m : Nat} (a : Fin n) (b : Fin m) : Fin (n * m) :=
  ⟨a.val * m + b.val, by
    have h1 : a.val + 1 ≤ n := a.isLt
    have h2 : (a.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m h1
    have h3 : a.val * m + b.val < a.val * m + m := Nat.add_lt_add_left b.isLt (a.val * m)
    have h4 : a.val * m + m = (a.val + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]
    omega⟩

theorem sumFin_cast {a b : Nat} (h : a = b) (f : Fin a → QComplex) :
    sumFin a f = sumFin b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  cases h; rfl

theorem sumFin_add_split (p q : Nat) (f : Fin (p + q) → QComplex) :
    sumFin (p + q) f =
    sumFin p (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) +
    sumFin q (fun j => f ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) := by
  induction q with
  | zero =>
    simp only [sumFin, QComplex.add_zero]
    exact sumFin_congr (fun _ => rfl)
  | succ q ih =>
    have hstep : sumFin (p + (q + 1)) f =
      sumFin (p + q) (fun i => f i.castSucc) + f (Fin.last (p + q)) := rfl
    rw [hstep, ih (fun i => f i.castSucc)]
    simp only [sumFin]
    rw [QComplex.add_assoc]
    congr 1

theorem sumFin_mul_split (n m : Nat) (f : Fin (n * m) → QComplex) :
    sumFin (n * m) f = sumFin n (fun a => sumFin m (fun b => f (prodIdx a b))) := by
  induction n with
  | zero =>
    have h0 : 0 * m = 0 := Nat.zero_mul m
    rw [sumFin_cast h0]
    rfl
  | succ n ih =>
    have hnm : (n + 1) * m = n * m + m := by rw [Nat.add_mul, Nat.one_mul]
    rw [sumFin_cast hnm]
    rw [sumFin_add_split (n * m) m]
    simp only [sumFin]
    rw [ih (fun x => f ⟨x.val, hnm ▸ Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (n * m) m)⟩)]
    rfl

theorem pos_right_of_fin_mul {n m : Nat} (x : Fin (n * m)) : 0 < m := by
  cases m with
  | zero =>
    have hx : x.val < n * 0 := x.isLt
    simp at hx
  | succ m => exact Nat.succ_pos m

def fstIdx {n m : Nat} (x : Fin (n * m)) : Fin n :=
  ⟨x.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm n m))⟩

def sndIdx {n m : Nat} (x : Fin (n * m)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt x.val (pos_right_of_fin_mul x)⟩

theorem prodIdx_fst {n m : Nat} (a : Fin n) (b : Fin m) :
    fstIdx (prodIdx a b) = a := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le b.val) b.isLt
  apply Fin.ext
  simp only [fstIdx, prodIdx]
  rw [Nat.mul_comm a.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt b.isLt, Nat.add_zero]

theorem prodIdx_snd {n m : Nat} (a : Fin n) (b : Fin m) :
    sndIdx (prodIdx a b) = b := by
  apply Fin.ext
  simp only [sndIdx, prodIdx]
  rw [Nat.mul_comm a.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

theorem prodIdx_eta {n m : Nat} (x : Fin (n * m)) :
    prodIdx (fstIdx x) (sndIdx x) = x := by
  apply Fin.ext
  simp only [prodIdx, fstIdx, sndIdx]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.val m

/-! ## Section 3: Arbitrary Finite-Dimensional Complex Matrices `Mat n` -/

abbrev Mat (n : Nat) := Fin n → Fin n → QComplex

namespace Mat

def zero (n : Nat) : Mat n := fun _ _ => 0

def eye (n : Nat) : Mat n := fun i j => if i = j then 1 else 0

def add {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def sub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j
def neg {n : Nat} (A : Mat n) : Mat n := fun i j => -(A i j)
def smul {n : Nat} (c : QComplex) (A : Mat n) : Mat n := fun i j => c * A i j
def smulRat {n : Nat} (r : Rat) (A : Mat n) : Mat n := smul (QComplex.ofRat r) A

def mul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => sumFin n (fun k => A i k * B k j)

def dag {n : Nat} (A : Mat n) : Mat n :=
  fun i j => QComplex.conj (A j i)

def tr {n : Nat} (A : Mat n) : QComplex :=
  sumFin n (fun i => A i i)

def frobNormSq {n : Nat} (A : Mat n) : Rat :=
  sumFinRat n (fun i => sumFinRat n (fun j => QComplex.normSq (A i j)))

def comm {n : Nat} (A B : Mat n) : Mat n := sub (mul A B) (mul B A)
def anticomm {n : Nat} (A B : Mat n) : Mat n := add (mul A B) (mul B A)

theorem ext {n : Nat} {A B : Mat n} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem frobNormSq_nonneg {n : Nat} (A : Mat n) : (0 : Rat) ≤ frobNormSq A :=
  sumFinRat_nonneg n _ (fun i => sumFinRat_nonneg n _ (fun j => QComplex.normSq_nonneg (A i j)))

theorem frobNormSq_pos_of_ne_zero {n : Nat} {A : Mat n} (hA : ∃ i j, A i j ≠ 0) :
    (0 : Rat) < frobNormSq A := by
  rcases hA with ⟨i0, j0, hij⟩
  apply sumFinRat_pos_of_exists n _ (fun i => sumFinRat_nonneg n _ (fun j => QComplex.normSq_nonneg (A i j))) i0
  exact sumFinRat_pos_of_exists n _ (fun j => QComplex.normSq_nonneg (A i0 j)) j0
    (QComplex.normSq_pos_of_ne_zero hij)

theorem mul_assoc {n : Nat} (A B C : Mat n) : mul (mul A B) C = mul A (mul B C) := by
  apply ext; intro i j
  simp only [mul]
  calc
    sumFin n (fun k => sumFin n (fun l => A i l * B l k) * C k j)
        = sumFin n (fun k => sumFin n (fun l => (A i l * B l k) * C k j)) := by
            apply sumFin_congr; intro k; exact (sumFin_mul_right n _ _).symm
    _ = sumFin n (fun l => sumFin n (fun k => (A i l * B l k) * C k j)) :=
            sumFin_comm n n _
    _ = sumFin n (fun l => sumFin n (fun k => A i l * (B l k * C k j))) := by
            apply sumFin_congr; intro l; apply sumFin_congr; intro k; exact QComplex.mul_assoc _ _ _
    _ = sumFin n (fun l => A i l * sumFin n (fun k => B l k * C k j)) := by
            apply sumFin_congr; intro l; exact sumFin_mul_left n _ _

theorem mul_zero {n : Nat} (A : Mat n) : mul A (zero n) = zero n := by
  apply ext; intro i j
  simp only [mul, zero]
  rw [sumFin_congr (g := fun _ => 0) (fun k => QComplex.mul_zero _)]
  exact sumFin_zero n

theorem zero_mul {n : Nat} (A : Mat n) : mul (zero n) A = zero n := by
  apply ext; intro i j
  simp only [mul, zero]
  rw [sumFin_congr (g := fun _ => 0) (fun k => QComplex.zero_mul _)]
  exact sumFin_zero n

theorem mul_eye {n : Nat} (A : Mat n) : mul A (eye n) = A := by
  apply ext; intro i j
  simp only [mul, eye]
  rw [sumFin_congr (g := fun k => if k = j then A i j else 0)]
  · exact sumFin_single n j (A i j)
  · intro k
    by_cases hkj : k = j
    · subst hkj; simp [QComplex.mul_one]
    · simp [hkj, QComplex.mul_zero]

theorem eye_mul {n : Nat} (A : Mat n) : mul (eye n) A = A := by
  apply ext; intro i j
  simp only [mul, eye]
  rw [sumFin_congr (g := fun k => if k = i then A i j else 0)]
  · exact sumFin_single n i (A i j)
  · intro k
    by_cases hki : k = i
    · subst hki; simp [QComplex.one_mul]
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik, QComplex.zero_mul]

theorem mul_add {n : Nat} (A B C : Mat n) : mul A (add B C) = add (mul A B) (mul A C) := by
  apply ext; intro i j
  simp only [mul, add]
  rw [sumFin_congr (g := fun k => A i k * B k j + A i k * C k j) (fun k => QComplex.mul_add _ _ _)]
  exact sumFin_add n _ _

theorem add_mul {n : Nat} (A B C : Mat n) : mul (add A B) C = add (mul A C) (mul B C) := by
  apply ext; intro i j
  simp only [mul, add]
  rw [sumFin_congr (g := fun k => A i k * C k j + B i k * C k j) (fun k => QComplex.add_mul _ _ _)]
  exact sumFin_add n _ _

theorem mul_sub {n : Nat} (A B C : Mat n) : mul A (sub B C) = sub (mul A B) (mul A C) := by
  apply ext; intro i j
  simp only [mul, sub]
  rw [sumFin_congr (g := fun k => A i k * B k j - A i k * C k j)]
  · exact sumFin_sub n _ _
  · intro k
    rw [QComplex.sub_eq_add_neg, QComplex.mul_add, QComplex.mul_neg, ← QComplex.sub_eq_add_neg]

theorem mul_smul {n : Nat} (c : QComplex) (A B : Mat n) :
    mul A (smul c B) = smul c (mul A B) := by
  apply ext; intro i j
  simp only [mul, smul]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro k
  rw [← QComplex.mul_assoc, QComplex.mul_comm (A i k) c, QComplex.mul_assoc]

theorem smul_mul {n : Nat} (c : QComplex) (A B : Mat n) :
    mul (smul c A) B = smul c (mul A B) := by
  apply ext; intro i j
  simp only [mul, smul]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro k
  exact QComplex.mul_assoc _ _ _

theorem dag_mul {n : Nat} (A B : Mat n) : dag (mul A B) = mul (dag B) (dag A) := by
  apply ext; intro i j
  simp only [dag, mul]
  suffices ∀ m (f : Fin m → QComplex), QComplex.conj (sumFin m f) = sumFin m (fun k => QComplex.conj (f k)) by
    rw [this]
    apply sumFin_congr; intro k
    rw [QComplex.conj_mul, QComplex.mul_comm]
  intro m f
  induction m with
  | zero => exact QComplex.conj_zero
  | succ m ihm => simp [sumFin, QComplex.conj_add, ihm]

theorem dag_dag {n : Nat} (A : Mat n) : dag (dag A) = A := by
  apply ext; intro i j
  simp only [dag, QComplex.conj_conj]

theorem tr_zero (n : Nat) : tr (zero n) = 0 := sumFin_zero n

theorem tr_add {n : Nat} (A B : Mat n) : tr (add A B) = tr A + tr B :=
  sumFin_add n _ _

theorem tr_sub {n : Nat} (A B : Mat n) : tr (sub A B) = tr A - tr B :=
  sumFin_sub n _ _

theorem tr_smul {n : Nat} (c : QComplex) (A : Mat n) : tr (smul c A) = c * tr A :=
  sumFin_mul_left n c _

theorem tr_mul_comm {n : Nat} (A B : Mat n) : tr (mul A B) = tr (mul B A) := by
  simp only [tr, mul]
  rw [sumFin_comm n n]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  exact QComplex.mul_comm _ _

theorem tr_mul_dag {n : Nat} (A : Mat n) :
    tr (mul A (dag A)) = QComplex.ofRat (frobNormSq A) := by
  simp only [tr, mul, dag, frobNormSq]
  rw [← sumFin_ofRat]
  apply sumFin_congr; intro i
  rw [← sumFin_ofRat]
  apply sumFin_congr; intro j
  exact QComplex.mul_conj (A i j)

/-! ### Support-orthogonality vanishing lemmas -/

theorem tr_Q_comm_eq_zero {n : Nat} (Q H rho : Mat n)
    (hQrho : mul Q rho = zero n) (hrhoQ : mul rho Q = zero n) :
    tr (mul Q (smul QComplex.negI (comm H rho))) = 0 := by
  rw [mul_smul, tr_smul]
  simp only [comm]
  rw [mul_sub, tr_sub]
  have h1 : tr (mul Q (mul H rho)) = 0 := by
    rw [← mul_assoc, tr_mul_comm, ← mul_assoc, hrhoQ, zero_mul, tr_zero]
  have h2 : tr (mul Q (mul rho H)) = 0 := by
    rw [← mul_assoc, hQrho, zero_mul, tr_zero]
  rw [h1, h2]
  ext <;> simp <;> grind

theorem tr_Q_anticomm_eq_zero {n : Nat} (Q A rho : Mat n)
    (hQrho : mul Q rho = zero n) (hrhoQ : mul rho Q = zero n) :
    tr (mul Q (anticomm A rho)) = 0 := by
  simp only [anticomm]
  rw [mul_add, tr_add]
  have h1 : tr (mul Q (mul A rho)) = 0 := by
    rw [← mul_assoc, tr_mul_comm, ← mul_assoc, hrhoQ, zero_mul, tr_zero]
  have h2 : tr (mul Q (mul rho A)) = 0 := by
    rw [← mul_assoc, hQrho, zero_mul, tr_zero]
  rw [h1, h2, QComplex.add_zero]

/-! ## Section 4: GKLS Dissipators, Lemma 2.1, Theorem 2.2, Corollary 2.4 -/

def dissipator {n : Nat} (L X : Mat n) : Mat n :=
  sub (mul (mul L X) (dag L))
      (smulRat (1 / 2 : Rat) (anticomm (mul (dag L) L) X))

/-- A finite-sum GKLS generator `(H, [(γ_1, L_1), ..., (γ_k, L_k)])`. -/
structure GKLSGen (n : Nat) where
  H : Mat n
  jumps : List (Rat × Mat n)
  rates_nonneg : ∀ p ∈ jumps, (0 : Rat) ≤ p.1

def sumJumps {n : Nat} : List (Rat × Mat n) → Mat n → Mat n
  | [], _ => zero n
  | (g, L) :: rest, X => add (smulRat g (dissipator L X)) (sumJumps rest X)

def applyGKLS {n : Nat} (G : GKLSGen n) (X : Mat n) : Mat n :=
  add (smul QComplex.negI (comm G.H X)) (sumJumps G.jumps X)

def addGKLS {n : Nat} (G1 G2 : GKLSGen n) : GKLSGen n where
  H := add G1.H G2.H
  jumps := G1.jumps ++ G2.jumps
  rates_nonneg := by
    intro p hp
    cases List.mem_append.mp hp with
    | inl h1 => exact G1.rates_nonneg p h1
    | inr h2 => exact G2.rates_nonneg p h2

def outwardFlow {n : Nat} (Q : Mat n) (G : GKLSGen n) (rho : Mat n) : QComplex :=
  tr (mul Q (applyGKLS G rho))

/-- Lemma 2.1 (step 1): Anticommutator vanishes from the Q-trace of every dissipator. -/
theorem tr_Q_dissipator_eq_jump {n : Nat} (Q L rho : Mat n)
    (hQrho : mul Q rho = zero n) (hrhoQ : mul rho Q = zero n) :
    tr (mul Q (dissipator L rho)) = tr (mul Q (mul (mul L rho) (dag L))) := by
  simp only [dissipator]
  rw [mul_sub, tr_sub, smulRat, mul_smul, tr_smul]
  rw [tr_Q_anticomm_eq_zero Q (mul (dag L) L) rho hQrho hrhoQ]
  rw [QComplex.mul_zero, QComplex.sub_eq_add_neg]
  have hneg0 : -(0 : QComplex) = 0 := by ext <;> simp
  rw [hneg0, QComplex.add_zero]

/-- Lemma 2.1 (step 2): For an orthogonal projector `Q = Q† Q` and PSD state `ρ = R R†`,
    `Tr[Q L ρ L†] = ‖Q L R‖_F^2 ≥ 0` (exact rational sum of squares, imaginary part zero). -/
theorem tr_Q_jump_eq_frob {n : Nat} (Q L R : Mat n)
    (hQproj : mul (dag Q) Q = Q) :
    tr (mul Q (mul (mul L (mul R (dag R))) (dag L))) =
    QComplex.ofRat (frobNormSq (mul Q (mul L R))) := by
  have h1 : mul Q (mul (mul L (mul R (dag R))) (dag L)) =
            mul (mul (dag Q) Q) (mul (mul L (mul R (dag R))) (dag L)) := by
    rw [hQproj]
  rw [h1]
  have h2 : tr (mul (mul (dag Q) Q) (mul (mul L (mul R (dag R))) (dag L))) =
            tr (mul (mul Q (mul L R)) (dag (mul Q (mul L R)))) := by
    rw [dag_mul, dag_mul, mul_assoc, tr_mul_comm (dag Q)]
    simp only [mul_assoc]
  rw [h2, tr_mul_dag]

def sumJumpFrob {n : Nat} (Q R : Mat n) : List (Rat × Mat n) → Rat
  | [] => 0
  | (g, L) :: rest => g * frobNormSq (mul Q (mul L R)) + sumJumpFrob Q R rest

theorem sumJumpFrob_nonneg {n : Nat} (Q R : Mat n) (js : List (Rat × Mat n))
    (hjs : ∀ p ∈ js, (0 : Rat) ≤ p.1) :
    (0 : Rat) ≤ sumJumpFrob Q R js := by
  induction js with
  | nil => simp [sumJumpFrob]
  | cons p rest ih =>
    rcases p with ⟨g, L⟩
    simp only [sumJumpFrob]
    have hg : (0 : Rat) ≤ g := hjs (g, L) (List.Mem.head _)
    have hrest : ∀ q ∈ rest, (0 : Rat) ≤ q.1 := fun q hq => hjs q (List.Mem.tail _ hq)
    exact Rat.add_nonneg (Rat.mul_nonneg hg (frobNormSq_nonneg _)) (ih hrest)

/-- Lemma 2.1 (full arbitrary-dimension theorem): Every GKLS generator has exact
    real nonnegative outward support flow `∑_j γ_j ‖Q L_j R‖_F^2 ≥ 0`. -/
theorem lemma_2_1_outward_flow_formula {n : Nat} (Q R : Mat n) (G : GKLSGen n)
    (hQproj : mul (dag Q) Q = Q)
    (hQrho : mul Q (mul R (dag R)) = zero n)
    (hrhoQ : mul (mul R (dag R)) Q = zero n) :
    outwardFlow Q G (mul R (dag R)) = QComplex.ofRat (sumJumpFrob Q R G.jumps) := by
  simp only [outwardFlow, applyGKLS]
  rw [mul_add, tr_add, tr_Q_comm_eq_zero Q G.H (mul R (dag R)) hQrho hrhoQ, QComplex.zero_add]
  induction G.jumps with
  | nil =>
    simp [sumJumps, sumJumpFrob, mul_zero, tr_zero]
    rfl
  | cons p rest ih =>
    rcases p with ⟨g, L⟩
    simp only [sumJumps, sumJumpFrob]
    rw [mul_add, tr_add, smulRat, mul_smul, tr_smul]
    rw [tr_Q_dissipator_eq_jump Q L (mul R (dag R)) hQrho hrhoQ]
    rw [tr_Q_jump_eq_frob Q L R hQproj]
    rw [ih]
    ext <;> simp <;> grind

theorem lemma_2_1_outward_flow_nonneg {n : Nat} (Q R : Mat n) (G : GKLSGen n)
    (hQproj : mul (dag Q) Q = Q)
    (hQrho : mul Q (mul R (dag R)) = zero n)
    (hrhoQ : mul (mul R (dag R)) Q = zero n) :
    (0 : Rat) ≤ (outwardFlow Q G (mul R (dag R))).re ∧
    (outwardFlow Q G (mul R (dag R))).im = 0 := by
  rw [lemma_2_1_outward_flow_formula Q R G hQproj hQrho hrhoQ]
  exact ⟨sumJumpFrob_nonneg Q R G.jumps G.rates_nonneg, rfl⟩

theorem sumJumps_append {n : Nat} (j1 j2 : List (Rat × Mat n)) (X : Mat n) :
    sumJumps (j1 ++ j2) X = add (sumJumps j1 X) (sumJumps j2 X) := by
  induction j1 with
  | nil =>
    apply ext; intro i j
    simp [sumJumps, add, zero, QComplex.zero_add]
  | cons p rest ih =>
    rcases p with ⟨g, L⟩
    apply ext; intro i j
    simp only [List.cons_append, sumJumps, ih, add]
    exact (QComplex.add_assoc _ _ _).symm

theorem applyGKLS_add {n : Nat} (G1 G2 : GKLSGen n) (X : Mat n) :
    applyGKLS (addGKLS G1 G2) X = add (applyGKLS G1 X) (applyGKLS G2 X) := by
  apply ext; intro i j
  simp only [applyGKLS, addGKLS, comm, add_mul, mul_add, sumJumps_append, add, sub, smul]
  ext <;> simp <;> grind

/-- Theorem 2.2 (Exact additive GKLS no-cancellation & non-stationarity, arbitrary `n`):
    If `a_L(ρ) > 0`, then for every additive GKLS controller `K`,
    `a_{L+K}(ρ) ≥ a_L(ρ) > 0` and `(L + K)(ρ) ≠ 0`. -/
theorem theorem_2_2_exact_no_cancellation {n : Nat} (Q R : Mat n) (L K : GKLSGen n)
    (hQproj : mul (dag Q) Q = Q)
    (hQrho : mul Q (mul R (dag R)) = zero n)
    (hrhoQ : mul (mul R (dag R)) Q = zero n)
    (hLeaky : (0 : Rat) < (outwardFlow Q L (mul R (dag R))).re) :
    (outwardFlow Q L (mul R (dag R))).re ≤ (outwardFlow Q (addGKLS L K) (mul R (dag R))).re ∧
    applyGKLS (addGKLS L K) (mul R (dag R)) ≠ zero n := by
  have hadd : outwardFlow Q (addGKLS L K) (mul R (dag R)) =
              outwardFlow Q L (mul R (dag R)) + outwardFlow Q K (mul R (dag R)) := by
    simp only [outwardFlow]
    rw [applyGKLS_add, mul_add, tr_add]
  have hK := (lemma_2_1_outward_flow_nonneg Q R K hQproj hQrho hrhoQ).1
  have hge : (outwardFlow Q L (mul R (dag R))).re ≤
             (outwardFlow Q (addGKLS L K) (mul R (dag R))).re := by
    rw [hadd, QComplex.add_re]
    grind
  refine ⟨hge, ?_⟩
  intro hstat
  have h0 : outwardFlow Q (addGKLS L K) (mul R (dag R)) = 0 := by
    simp only [outwardFlow, hstat, mul_zero, tr_zero]
  have hre0 : (outwardFlow Q (addGKLS L K) (mul R (dag R))).re = 0 := by
    rw [h0]; rfl
  grind

/-- Corollary 2.4 (Code-space invariance cannot be repaired additively, arbitrary `n`):
    If a single jump `(γ_0, L_0)` in `L` satisfies `γ_0 > 0` and `Q L_0 R ≠ 0`,
    then `a_L(ρ) > 0`, so no additive GKLS controller `K` can make `ρ = R R†` stationary. -/
theorem corollary_2_4_code_space_non_invariant {n : Nat} (Q R : Mat n) (L K : GKLSGen n)
    (hQproj : mul (dag Q) Q = Q)
    (hQrho : mul Q (mul R (dag R)) = zero n)
    (hrhoQ : mul (mul R (dag R)) Q = zero n)
    (g0 : Rat) (L0 : Mat n) (hmem : (g0, L0) ∈ L.jumps)
    (hg0 : (0 : Rat) < g0)
    (hLeakJump : ∃ i j, mul Q (mul L0 R) i j ≠ 0) :
    (0 : Rat) < (outwardFlow Q L (mul R (dag R))).re ∧
    applyGKLS (addGKLS L K) (mul R (dag R)) ≠ zero n := by
  have hpos_sum : ∀ js : List (Rat × Mat n),
      (∀ p ∈ js, (0 : Rat) ≤ p.1) →
      (g0, L0) ∈ js →
      (0 : Rat) < sumJumpFrob Q R js := by
    intro js hnn hm
    induction js with
    | nil => cases hm
    | cons p rest ih =>
      rcases p with ⟨g, J⟩
      simp only [sumJumpFrob]
      have hg : (0 : Rat) ≤ g := hnn (g, J) (List.Mem.head _)
      have hrest_nn : ∀ q ∈ rest, (0 : Rat) ≤ q.1 := fun q hq => hnn q (List.Mem.tail _ hq)
      cases hm with
      | head =>
        have hf : (0 : Rat) < frobNormSq (mul Q (mul L0 R)) := frobNormSq_pos_of_ne_zero hLeakJump
        have hmul : (0 : Rat) < g0 * frobNormSq (mul Q (mul L0 R)) := by
          have h1 : (0 : Rat) ≤ g0 * frobNormSq (mul Q (mul L0 R)) :=
            Rat.mul_nonneg (by grind) (by grind)
          have hne : g0 * frobNormSq (mul Q (mul L0 R)) ≠ 0 := by
            intro hz
            have hinv : g0 * g0⁻¹ = 1 := Rat.mul_inv_cancel g0 (by grind)
            have : (g0 * frobNormSq (mul Q (mul L0 R))) * g0⁻¹ = 0 := by rw [hz]; simp
            have hsimp : (g0 * frobNormSq (mul Q (mul L0 R))) * g0⁻¹ = frobNormSq (mul Q (mul L0 R)) := by
              rw [Rat.mul_comm g0, Rat.mul_assoc, hinv, Rat.mul_one]
            rw [hsimp] at this
            grind
          grind
        have htail : (0 : Rat) ≤ sumJumpFrob Q R rest := sumJumpFrob_nonneg Q R rest hrest_nn
        grind
      | tail _ htail_mem =>
        have hhead : (0 : Rat) ≤ g * frobNormSq (mul Q (mul J R)) :=
          Rat.mul_nonneg hg (frobNormSq_nonneg _)
        have htail_pos : (0 : Rat) < sumJumpFrob Q R rest := ih hrest_nn htail_mem
        grind
  have hLeaky : (0 : Rat) < (outwardFlow Q L (mul R (dag R))).re := by
    rw [lemma_2_1_outward_flow_formula Q R L hQproj hQrho hrhoQ]
    exact hpos_sum L.jumps L.rates_nonneg hmem
  exact ⟨hLeaky, (theorem_2_2_exact_no_cancellation Q R L K hQproj hQrho hrhoQ hLeaky).2⟩

/-! ## Section 5: Ancilla-Assisted Exact No-Cancellation (Theorem 2.5, arbitrary `n, m`) -/

def kron {n m : Nat} (A : Mat n) (B : Mat m) : Mat (n * m) :=
  fun x y => A (fstIdx x) (fstIdx y) * B (sndIdx x) (sndIdx y)

theorem kron_prodIdx {n m : Nat} (A : Mat n) (B : Mat m)
    (a1 a2 : Fin n) (b1 b2 : Fin m) :
    kron A B (prodIdx a1 b1) (prodIdx a2 b2) = A a1 a2 * B b1 b2 := by
  simp only [kron, prodIdx_fst, prodIdx_snd]

def ptraceA {n m : Nat} (Omega : Mat (n * m)) : Mat n :=
  fun a1 a2 => sumFin m (fun b => Omega (prodIdx a1 b) (prodIdx a2 b))

theorem kron_eye_dag {n m : Nat} (A : Mat n) :
    dag (kron A (eye m)) = kron (dag A) (eye m) := by
  apply ext; intro x y
  simp only [dag, kron, eye]
  by_cases h : sndIdx y = sndIdx x
  · have h' : sndIdx x = sndIdx y := h.symm
    simp only [h, ite_true, QComplex.mul_one]
  · have h' : sndIdx x ≠ sndIdx y := fun heq => h heq.symm
    simp only [h, h', ite_false, QComplex.mul_zero, QComplex.conj_zero]

theorem kron_eye_eye (n m : Nat) : kron (eye n) (eye m) = eye (n * m) := by
  apply ext; intro x y
  simp only [kron, eye]
  by_cases hxy : x = y
  · subst hxy; simp [QComplex.mul_one]
  · simp only [hxy, ite_false]
    by_cases hf : fstIdx x = fstIdx y
    · have hs : sndIdx x ≠ sndIdx y := by
        intro hseq
        apply hxy
        rw [← prodIdx_eta x, ← prodIdx_eta y, hf, hseq]
      simp [hs, QComplex.mul_zero]
    · simp [hf, QComplex.zero_mul]

theorem kron_eye_mul {n m : Nat} (A B : Mat n) :
    mul (kron A (eye m)) (kron B (eye m)) = kron (mul A B) (eye m) := by
  apply ext; intro x y
  rw [← prodIdx_eta x, ← prodIdx_eta y]
  generalize fstIdx x = a1
  generalize sndIdx x = b1
  generalize fstIdx y = a2
  generalize sndIdx y = b2
  simp only [mul]
  rw [sumFin_mul_split n m, kron_prodIdx]
  simp only [mul]
  rw [sumFin_congr (g := fun c => A a1 c * B c a2 * eye m b1 b2)]
  · rw [sumFin_mul_right]
  · intro c
    rw [sumFin_congr (g := fun d => if d = b1 then A a1 c * B c a2 * eye m b1 b2 else 0)]
    · exact sumFin_single m b1 _
    · intro d
      rw [kron_prodIdx, kron_prodIdx]
      simp only [eye]
      by_cases hdb : d = b1
      · cases hdb
        simp only [ite_true, QComplex.mul_one, QComplex.mul_assoc]
      · have hbd : b1 ≠ d := fun h => hdb h.symm
        simp [hdb, hbd, QComplex.mul_zero, QComplex.zero_mul]

/-- Partial-trace reduction for left/right local operators `A ⊗ I_m`:
    `Tr_A[(A ⊗ I_m) Ω (B ⊗ I_m)] = A Tr_A(Ω) B`. -/
theorem ptraceA_sandwich {n m : Nat} (A B : Mat n) (Omega : Mat (n * m)) :
    ptraceA (mul (mul (kron A (eye m)) Omega) (kron B (eye m))) =
    mul (mul A (ptraceA Omega)) B := by
  apply ext; intro a1 a2
  simp only [ptraceA, mul]
  have hlhs : ∀ b : Fin m,
      sumFin (n * m) (fun z =>
        sumFin (n * m) (fun w => kron A (eye m) (prodIdx a1 b) w * Omega w z) *
        kron B (eye m) z (prodIdx a2 b)) =
      sumFin n (fun e => sumFin n (fun c => A a1 c * Omega (prodIdx c b) (prodIdx e b)) * B e a2) := by
    intro b
    rw [sumFin_mul_split n m]
    apply sumFin_congr; intro e
    rw [sumFin_congr (g := fun f =>
        if f = b then sumFin n (fun c => A a1 c * Omega (prodIdx c b) (prodIdx e b)) * B e a2 else 0)]
    · exact sumFin_single m b _
    · intro f
      rw [kron_prodIdx]
      simp only [eye]
      by_cases hfb : f = b
      · cases hfb
        simp only [ite_true, QComplex.mul_one]
        congr 1
        rw [sumFin_mul_split n m]
        apply sumFin_congr; intro c
        rw [sumFin_congr (g := fun d => if d = b then A a1 c * Omega (prodIdx c b) (prodIdx e b) else 0)]
        · exact sumFin_single m b _
        · intro d
          rw [kron_prodIdx]
          simp only [eye]
          by_cases hdb : d = b
          · cases hdb; simp [QComplex.mul_one]
          · have hbd : b ≠ d := fun h => hdb h.symm
            simp [hdb, hbd, QComplex.mul_zero, QComplex.zero_mul]
      · simp [hfb, QComplex.mul_zero]
  rw [sumFin_congr hlhs]
  rw [sumFin_comm m n]
  apply sumFin_congr; intro e
  rw [sumFin_mul_right]
  congr 1
  rw [sumFin_comm m n]
  apply sumFin_congr; intro c
  rw [sumFin_mul_left]

theorem ptraceA_add {n m : Nat} (X Y : Mat (n * m)) :
    ptraceA (add X Y) = add (ptraceA X) (ptraceA Y) := by
  apply ext; intro a1 a2; exact sumFin_add m _ _

theorem ptraceA_sub {n m : Nat} (X Y : Mat (n * m)) :
    ptraceA (sub X Y) = sub (ptraceA X) (ptraceA Y) := by
  apply ext; intro a1 a2; exact sumFin_sub m _ _

theorem ptraceA_smul {n m : Nat} (c : QComplex) (X : Mat (n * m)) :
    ptraceA (smul c X) = smul c (ptraceA X) := by
  apply ext; intro a1 a2; exact sumFin_mul_left m c _

theorem ptraceA_zero (n m : Nat) : ptraceA (zero (n * m)) = zero n := by
  apply ext; intro a1 a2; exact sumFin_zero m

theorem ptraceA_left {n m : Nat} (A : Mat n) (Omega : Mat (n * m)) :
    ptraceA (mul (kron A (eye m)) Omega) = mul A (ptraceA Omega) := by
  have h1 : mul (kron A (eye m)) Omega =
            mul (mul (kron A (eye m)) Omega) (kron (eye n) (eye m)) := by
    rw [kron_eye_eye, mul_eye]
  rw [h1, ptraceA_sandwich A (eye n) Omega, mul_eye]

theorem ptraceA_right {n m : Nat} (B : Mat n) (Omega : Mat (n * m)) :
    ptraceA (mul Omega (kron B (eye m))) = mul (ptraceA Omega) B := by
  have h1 : mul Omega (kron B (eye m)) =
            mul (mul (kron (eye n) (eye m)) Omega) (kron B (eye m)) := by
    rw [kron_eye_eye, eye_mul]
  rw [h1, ptraceA_sandwich (eye n) B Omega, eye_mul]

theorem tr_kron_eye {n m : Nat} (Q : Mat n) (Omega : Mat (n * m)) :
    tr (mul (kron Q (eye m)) Omega) = tr (mul Q (ptraceA Omega)) := by
  have htr : tr (mul (kron Q (eye m)) Omega) = tr (ptraceA (mul (kron Q (eye m)) Omega)) := by
    simp only [tr, ptraceA]
    exact sumFin_mul_split n m (fun x => mul (kron Q (eye m)) Omega x x)
  rw [htr, ptraceA_left]

/-- Lift a system GKLS generator `L` on `Mat n` to `L ⊗ id_A` on `Mat (n * m)`. -/
def liftLocalGKLS {n : Nat} (m : Nat) (L : GKLSGen n) : GKLSGen (n * m) where
  H := kron L.H (eye m)
  jumps := L.jumps.map (fun p => (p.1, kron p.2 (eye m)))
  rates_nonneg := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact L.rates_nonneg q hq

theorem ptraceA_dissipator_local {n m : Nat} (J : Mat n) (Omega : Mat (n * m)) :
    ptraceA (dissipator (kron J (eye m)) Omega) = dissipator J (ptraceA Omega) := by
  simp only [dissipator, anticomm, smulRat]
  rw [kron_eye_dag, kron_eye_mul]
  rw [ptraceA_sub, ptraceA_sandwich J (dag J) Omega, ptraceA_smul, ptraceA_add,
      ptraceA_left, ptraceA_right]

theorem ptraceA_localGKLS {n m : Nat} (L : GKLSGen n) (Omega : Mat (n * m)) :
    ptraceA (applyGKLS (liftLocalGKLS m L) Omega) = applyGKLS L (ptraceA Omega) := by
  simp only [applyGKLS, liftLocalGKLS, comm]
  rw [ptraceA_add, ptraceA_smul, ptraceA_sub, ptraceA_left, ptraceA_right]
  congr 1
  induction L.jumps with
  | nil => simp [sumJumps, ptraceA_zero]
  | cons p rest ih =>
    rcases p with ⟨g, J⟩
    simp only [List.map_cons, sumJumps, smulRat]
    rw [ptraceA_add, ptraceA_smul, ptraceA_dissipator_local J Omega, ih]

/-- Theorem 2.5 (Ancilla-assisted exact no-cancellation, arbitrary `n` and `m`):
    If the system noise acts locally as `L ⊗ id_A` and `Ω = R R†` is any joint state
    supported in `P ⊗ H_A` (so `(Q ⊗ I_m) Ω = Ω (Q ⊗ I_m) = 0`) with system marginal
    `Tr_A(Ω) = ρ` satisfying `a_L(ρ) > 0`, then for EVERY joint GKLS controller `K_SA`,
    `Tr[(Q ⊗ I_m) ((L ⊗ id_A + K_SA)(Ω))] ≥ a_L(ρ) > 0` and `(L ⊗ id_A + K_SA)(Ω) ≠ 0`. -/
theorem theorem_2_5_ancilla_no_cancellation {n m : Nat}
    (Q : Mat n) (R : Mat (n * m)) (L : GKLSGen n) (KSA : GKLSGen (n * m))
    (hQproj : mul (dag Q) Q = Q)
    (hQOmega : mul (kron Q (eye m)) (mul R (dag R)) = zero (n * m))
    (hOmegaQ : mul (mul R (dag R)) (kron Q (eye m)) = zero (n * m))
    (hLeaky : (0 : Rat) < (outwardFlow Q L (ptraceA (mul R (dag R)))).re) :
    (outwardFlow Q L (ptraceA (mul R (dag R)))).re ≤
      (outwardFlow (kron Q (eye m)) (addGKLS (liftLocalGKLS m L) KSA) (mul R (dag R))).re ∧
    applyGKLS (addGKLS (liftLocalGKLS m L) KSA) (mul R (dag R)) ≠ zero (n * m) := by
  have hQSA_proj : mul (dag (kron Q (eye m))) (kron Q (eye m)) = kron Q (eye m) := by
    rw [kron_eye_dag, kron_eye_mul, hQproj]
  have hlocal_eq :
      outwardFlow (kron Q (eye m)) (liftLocalGKLS m L) (mul R (dag R)) =
      outwardFlow Q L (ptraceA (mul R (dag R))) := by
    simp only [outwardFlow]
    rw [tr_kron_eye, ptraceA_localGKLS]
  have hLeakySA : (0 : Rat) <
      (outwardFlow (kron Q (eye m)) (liftLocalGKLS m L) (mul R (dag R))).re := by
    rw [hlocal_eq]; exact hLeaky
  have hthm := theorem_2_2_exact_no_cancellation
    (kron Q (eye m)) R (liftLocalGKLS m L) KSA hQSA_proj hQOmega hOmegaQ hLeakySA
  rw [hlocal_eq] at hthm
  exact hthm

/-! ## Section 6: Exact GKLS Representation of Poisson Reset (Lemma 4.1, arbitrary `n`) -/

def ketBra {n : Nat} (i j : Fin n) : Mat n :=
  fun r c => if r = i ∧ c = j then 1 else 0

def diagState {n : Nat} (p : Fin n → Rat) : Mat n :=
  fun r c => if r = c then QComplex.ofRat (p r) else 0

theorem dissipator_ketBra {n : Nat} (i j : Fin n) (X : Mat n) :
    dissipator (ketBra i j) X =
    sub (fun r c => if r = i ∧ c = i then X j j else 0)
        (smulRat (1 / 2 : Rat)
          (fun r c => (if r = j then X j c else 0) + (if c = j then X r j else 0))) := by
  apply ext; intro r c
  simp only [dissipator, anticomm, smulRat, smul, sub, add, mul, dag, ketBra]
  congr 1
  · rw [sumFin_congr (g := fun k => if k = j then (if r = i then X j j else 0) * (if c = i then 1 else 0) else 0)]
    · rw [sumFin_single n j]
      by_cases hri : r = i <;> by_cases hci : c = i <;>
        simp [hri, hci, QComplex.mul_one, QComplex.mul_zero]
    · intro k
      by_cases hkj : k = j
      · cases hkj
        rw [sumFin_congr (g := fun l => if l = j then (if r = i then 1 else 0) * X j j else 0)]
        · rw [sumFin_single n j]
          by_cases hri : r = i <;> by_cases hci : c = i <;>
            simp [hri, hci, QComplex.one_mul, QComplex.zero_mul, QComplex.conj_one, QComplex.conj_zero]
        · intro l
          by_cases hlj : l = j
          · cases hlj; simp
          · simp [hlj, QComplex.zero_mul]
      · simp [hkj, QComplex.conj_zero, QComplex.mul_zero]
  · congr 1
    congr 1
    · rw [sumFin_congr (g := fun k => if k = j then (if r = j then 1 else 0) * X j c else 0)]
      · rw [sumFin_single n j]
        by_cases hrj : r = j <;> simp [hrj, QComplex.one_mul, QComplex.zero_mul]
      · intro k
        have hinner : sumFin n (fun l => QComplex.conj (if l = i ∧ r = j then (1 : QComplex) else 0) *
                                         (if l = i ∧ k = j then 1 else 0)) =
                      if r = j ∧ k = j then 1 else 0 := by
          rw [sumFin_congr (g := fun l => if l = i then (if r = j ∧ k = j then 1 else 0) else 0)]
          · exact sumFin_single n i _
          · intro l
            by_cases hli : l = i
            · cases hli
              by_cases hrj : r = j <;> by_cases hkj : k = j <;>
                simp [hrj, hkj, QComplex.conj_one, QComplex.conj_zero, QComplex.mul_one, QComplex.mul_zero]
            · simp [hli, QComplex.conj_zero, QComplex.zero_mul]
        rw [hinner]
        by_cases hkj : k = j
        · cases hkj; simp
        · simp [hkj, QComplex.zero_mul]
    · rw [sumFin_congr (g := fun k => if k = j then X r j * (if c = j then 1 else 0) else 0)]
      · rw [sumFin_single n j]
        by_cases hcj : c = j <;> simp [hcj, QComplex.mul_one, QComplex.mul_zero]
      · intro k
        have hinner : sumFin n (fun l => QComplex.conj (if l = i ∧ k = j then (1 : QComplex) else 0) *
                                         (if l = i ∧ c = j then 1 else 0)) =
                      if k = j ∧ c = j then 1 else 0 := by
          rw [sumFin_congr (g := fun l => if l = i then (if k = j ∧ c = j then 1 else 0) else 0)]
          · exact sumFin_single n i _
          · intro l
            by_cases hli : l = i
            · cases hli
              by_cases hkj : k = j <;> by_cases hcj : c = j <;>
                simp [hkj, hcj, QComplex.conj_one, QComplex.conj_zero, QComplex.mul_one, QComplex.mul_zero]
            · simp [hli, QComplex.conj_zero, QComplex.zero_mul]
        rw [hinner]
        by_cases hkj : k = j
        · cases hkj; simp
        · simp [hkj, QComplex.mul_zero]

/-- Lemma 4.1 (Exact GKLS jump realization of the replacement reset generator `R_ρ(X) = Tr(X)ρ - X`):
    Summing `p_i D[|i⟩⟨j|](X)` over all `i, j ∈ Fin n` yields `Tr(X) diag(p) - X` identically. -/
theorem lemma_4_1_reset_generator_is_gkls {n : Nat} (p : Fin n → Rat)
    (hsum : sumFinRat n p = 1) (X : Mat n) :
    (fun r c => sumFin n (fun i => sumFin n (fun j =>
      smulRat (p i) (dissipator (ketBra i j) X) r c))) =
    sub (smul (tr X) (diagState p)) X := by
  apply ext; intro r c
  have hinner : ∀ i j,
      smulRat (p i) (dissipator (ketBra i j) X) r c =
      QComplex.ofRat (p i) * (if r = i ∧ c = i then X j j else 0) -
      QComplex.ofRat (p i) * (QComplex.ofRat (1 / 2 : Rat) *
        ((if r = j then X j c else 0) + (if c = j then X r j else 0))) := by
    intro i j
    rw [dissipator_ketBra]
    simp only [smulRat, smul, sub]
    rw [QComplex.sub_eq_add_neg, QComplex.mul_add, QComplex.mul_neg, ← QComplex.sub_eq_add_neg]
  rw [sumFin_congr (fun i => sumFin_congr (fun j => hinner i j))]
  rw [sumFin_congr (fun i => sumFin_sub n _ _), sumFin_sub]
  simp only [sub, smul, diagState, tr]
  congr 1
  · rw [sumFin_congr (g := fun i => if i = r then (if r = c then QComplex.ofRat (p r) * sumFin n (fun j => X j j) else 0) else 0)]
    · rw [sumFin_single n r]
      by_cases hrc : r = c
      · subst hrc; simp [QComplex.mul_comm]
      · simp [hrc, QComplex.mul_zero]
    · intro i
      rw [sumFin_mul_left]
      by_cases hir : i = r
      · cases hir
        by_cases hrc : r = c
        · cases hrc; simp
        · have hcr : c ≠ r := fun h => hrc h.symm
          have h0 : sumFin n (fun j => if r = r ∧ c = r then X j j else 0) = 0 := by
            rw [sumFin_congr (g := fun _ => 0) (fun _ => by simp [hcr])]
            exact sumFin_zero n
          rw [h0, QComplex.mul_zero]
          simp [hrc]
      · have hri : r ≠ i := fun h => hir h.symm
        have h0 : sumFin n (fun j => if r = i ∧ c = i then X j j else 0) = 0 := by
          rw [sumFin_congr (g := fun _ => 0) (fun _ => by simp [hri])]
          exact sumFin_zero n
        simp only [hir, ite_false, h0, QComplex.mul_zero]
  · have hj : ∀ i,
        sumFin n (fun j =>
          QComplex.ofRat (p i) * (QComplex.ofRat (1 / 2 : Rat) *
            ((if r = j then X j c else 0) + (if c = j then X r j else 0)))) =
        QComplex.ofRat (p i) * X r c := by
      intro i
      rw [sumFin_mul_left, sumFin_mul_left, sumFin_add]
      have h1 : sumFin n (fun j => if r = j then X j c else 0) = X r c := by
        rw [sumFin_congr (g := fun j => if j = r then X r c else 0)]
        · exact sumFin_single n r _
        · intro j
          by_cases hjr : j = r
          · cases hjr; simp
          · have hrj : r ≠ j := fun h => hjr h.symm; simp [hjr, hrj]
      have h2 : sumFin n (fun j => if c = j then X r j else 0) = X r c := by
        rw [sumFin_congr (g := fun j => if j = c then X r c else 0)]
        · exact sumFin_single n c _
        · intro j
          by_cases hjc : j = c
          · cases hjc; simp
          · have hcj : c ≠ j := fun h => hjc h.symm; simp [hjc, hcj]
      rw [h1, h2]
      congr 1
      ext <;> simp <;> grind
    rw [sumFin_congr hj, sumFin_mul_right, sumFin_ofRat, hsum]
    exact QComplex.one_mul (X r c)

end Mat

/-! ## Section 7: Dynamic Corridor, Escape Time, Two-State Model, and SSH Horizon -/

/-- Corollary 3.3 (Stationary-state corridor bound, exact rational algebra). -/
theorem corollary_3_3_stationary_corridor (a M Gamma d : Rat)
    (hMG : (0 : Rat) < M + Gamma)
    (hIneq : (0 : Rat) ≥ a - ((1 / 2 : Rat) * (M + Gamma)) * d) :
    (2 * a) / (M + Gamma) ≤ d := by
  have hinv : (0 : Rat) ≤ (M + Gamma)⁻¹ := by
    have hpos : (0 : Rat) < (M + Gamma)⁻¹ := Rat.inv_pos.mpr hMG
    grind
  have h2 : (2 * a) * (M + Gamma)⁻¹ ≤ ((M + Gamma) * d) * (M + Gamma)⁻¹ := by
    have hdiff : (0 : Rat) ≤ ((M + Gamma) * d - 2 * a) * (M + Gamma)⁻¹ :=
      Rat.mul_nonneg (by grind) hinv
    grind
  have hcancel : ((M + Gamma) * d) * (M + Gamma)⁻¹ = d := by
    rw [Rat.mul_comm (M + Gamma) d, Rat.mul_assoc, Rat.mul_inv_cancel (M + Gamma) (by grind), Rat.mul_one]
  rw [Rat.div_def, ← hcancel]
  exact h2

/-- Theorem 3.2 (Dynamic corridor contradiction bound):
    If `q(T) - q(0) ≥ c * T` with `c = a - (M+Γ)δ/2 > 0` and `0 ≤ q(0), q(T) ≤ 1`,
    then `T ≤ 1 / c` (so no trajectory can stay within `δ < 2a/(M+Γ)` forever). -/
theorem theorem_3_2_corridor_duration_cap (a M Gamma delta q0 qT T : Rat)
    (hq0 : (0 : Rat) ≤ q0) (hqT : qT ≤ 1)
    (hc : (0 : Rat) < a - ((1 / 2 : Rat) * (M + Gamma)) * delta)
    (hDrift : qT - q0 ≥ (a - ((1 / 2 : Rat) * (M + Gamma)) * delta) * T) :
    T ≤ 1 / (a - ((1 / 2 : Rat) * (M + Gamma)) * delta) := by
  let c := a - ((1 / 2 : Rat) * (M + Gamma)) * delta
  have hc' : (0 : Rat) < c := hc
  have hbound : c * T ≤ 1 := by grind
  have hinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc'
  have hmul : (0 : Rat) ≤ (1 - c * T) * c⁻¹ := Rat.mul_nonneg (by grind) (by grind)
  have hcancel : (c * T) * c⁻¹ = T := by
    rw [Rat.mul_comm c T, Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one]
  change T ≤ 1 / c
  rw [Rat.div_def]
  grind

/-- Corollary 3.4 (Finite escape time from a forbidden corridor):
    If `q(t) ≥ c * t` and `q(t) ≤ δ / 2` with `c = a - (M+Γ)δ/2 > 0`,
    then `t ≤ δ / (2a - (M+Γ)δ)`. -/
theorem corollary_3_4_finite_escape_time (a M Gamma delta qt t : Rat)
    (hDen : (0 : Rat) < 2 * a - (M + Gamma) * delta)
    (hLower : qt ≥ (a - ((1 / 2 : Rat) * (M + Gamma)) * delta) * t)
    (hUpper : qt ≤ delta / 2) :
    t ≤ delta / (2 * a - (M + Gamma) * delta) := by
  have h1 : (2 * a - (M + Gamma) * delta) * t ≤ delta := by
    have hq2 : 2 * qt ≤ delta := by rw [Rat.div_def] at hUpper; grind
    grind
  have hinv : (0 : Rat) < (2 * a - (M + Gamma) * delta)⁻¹ := Rat.inv_pos.mpr hDen
  have hmul : (0 : Rat) ≤ (delta - (2 * a - (M + Gamma) * delta) * t) *
                          (2 * a - (M + Gamma) * delta)⁻¹ :=
    Rat.mul_nonneg (by grind) (by grind)
  have hcancel : ((2 * a - (M + Gamma) * delta) * t) * (2 * a - (M + Gamma) * delta)⁻¹ = t := by
    rw [Rat.mul_comm (2 * a - (M + Gamma) * delta) t, Rat.mul_assoc,
        Rat.mul_inv_cancel (2 * a - (M + Gamma) * delta) (by grind), Rat.mul_one]
  rw [Rat.div_def]
  grind

/-- Theorem 3.5 (Ancilla-assisted dynamic corridor algebra):
    With `s = √(2δ) ≥ 0` (`s^2 = 2δ`), `0 ≤ δ ≤ 2` (hence `δ ≤ s`), `a > 0`, `M ≥ 0`, `Γ ≥ 0`,
    nonpositive drift `a - ((2M + Γ)/4)δ - (Γ/2)s ≤ 0` forces `2 a^2 ≤ (M + (3/2)Γ)^2 δ`. -/
theorem theorem_3_5_ancilla_corridor_algebra (a M Gamma delta s : Rat)
    (ha : (0 : Rat) < a) (hM : (0 : Rat) ≤ M) (hG : (0 : Rat) ≤ Gamma)
    (hsq : s * s = 2 * delta) (hdle : delta ≤ s)
    (hNonpos : a - ((2 * M + Gamma) / 4) * delta - (Gamma / 2) * s ≤ 0) :
    2 * (a * a) ≤ (M + (3 / 2 : Rat) * Gamma) * (M + (3 / 2 : Rat) * Gamma) * delta := by
  have hcoeff_nn : (0 : Rat) ≤ (2 * M + Gamma) / 4 := by
    have h4 : (0 : Rat) < (4 : Rat)⁻¹ := Rat.inv_pos.mpr (by grind)
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (by grind)
  have hstep1 : ((2 * M + Gamma) / 4) * delta ≤ ((2 * M + Gamma) / 4) * s := by
    have hdiff : (0 : Rat) ≤ ((2 * M + Gamma) / 4) * (s - delta) :=
      Rat.mul_nonneg hcoeff_nn (by grind)
    grind
  have hlin : a ≤ ((2 * M + 3 * Gamma) / 4) * s := by
    have hsum : ((2 * M + Gamma) / 4) * s + (Gamma / 2) * s = ((2 * M + 3 * Gamma) / 4) * s := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    grind
  have hlin_nn : (0 : Rat) ≤ ((2 * M + 3 * Gamma) / 4) * s := by grind
  have hsq_ineq : a * a ≤ (((2 * M + 3 * Gamma) / 4) * s) * (((2 * M + 3 * Gamma) / 4) * s) := by
    have h1 : (0 : Rat) ≤ (((2 * M + 3 * Gamma) / 4) * s - a) * (((2 * M + 3 * Gamma) / 4) * s + a) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have h2 : 2 * (a * a) ≤ 2 * ((((2 * M + 3 * Gamma) / 4) * s) * (((2 * M + 3 * Gamma) / 4) * s)) := by
    grind
  have hrhs : 2 * ((((2 * M + 3 * Gamma) / 4) * s) * (((2 * M + 3 * Gamma) / 4) * s)) =
              (M + (3 / 2 : Rat) * Gamma) * (M + (3 / 2 : Rat) * Gamma) * delta := by
    have hfactor : ((2 * M + 3 * Gamma) / 4) = (1 / 2 : Rat) * (M + (3 / 2 : Rat) * Gamma) := by
      rw [Rat.div_def]; grind
    rw [hfactor]
    have hrearr :
        2 * ((((1 / 2 : Rat) * (M + (3 / 2 : Rat) * Gamma)) * s) *
             (((1 / 2 : Rat) * (M + (3 / 2 : Rat) * Gamma)) * s)) =
        (1 / 2 : Rat) * ((M + (3 / 2 : Rat) * Gamma) * (M + (3 / 2 : Rat) * Gamma)) * (s * s) := by
      grind
    rw [hrearr, hsq]
    grind
  rw [← hrhs]
  exact h2

/-- Proposition 5.1 (Exact two-state stationary error and inverse-rate defect). -/
theorem proposition_5_1_two_state_stationary (lam mu kappa : Rat)
    (hDen : lam + mu + kappa ≠ 0) :
    let q := lam / (lam + mu + kappa)
    lam * (1 - q) - (mu + kappa) * q = 0 ∧
    lam - kappa * q = lam * (lam + mu) / (lam + mu + kappa) := by
  intro q
  have hq : q * (lam + mu + kappa) = lam := by
    simp only [q, Rat.div_def]
    rw [Rat.mul_assoc, Rat.inv_mul_cancel (lam + mu + kappa) hDen, Rat.mul_one]
  constructor
  · have h1 : lam * (1 - q) - (mu + kappa) * q = lam - q * (lam + mu + kappa) := by grind
    rw [h1, hq]; grind
  · rw [Rat.div_def]
    have hmul : (lam - kappa * q) * (lam + mu + kappa) = lam * (lam + mu) := by
      have : (lam - kappa * q) * (lam + mu + kappa) =
             lam * (lam + mu + kappa) - kappa * (q * (lam + mu + kappa)) := by grind
      rw [this, hq]; grind
    have hinv := Rat.mul_inv_cancel (lam + mu + kappa) hDen
    calc
      lam - kappa * q = (lam - kappa * q) * ((lam + mu + kappa) * (lam + mu + kappa)⁻¹) := by
        rw [hinv, Rat.mul_one]
      _ = ((lam - kappa * q) * (lam + mu + kappa)) * (lam + mu + kappa)⁻¹ := by
        rw [Rat.mul_assoc]
      _ = (lam * (lam + mu)) * (lam + mu + kappa)⁻¹ := by rw [hmul]

/-- Proposition 5.2 (Arbitrary 2×2 Hamiltonian has zero outward derivative at `|0⟩⟨0|`). -/
theorem proposition_5_2_two_state_hamiltonian_zero (Hc : Mat 2) :
    let Q : Mat 2 := Mat.ketBra ⟨1, by omega⟩ ⟨1, by omega⟩
    let rho : Mat 2 := Mat.ketBra ⟨0, by omega⟩ ⟨0, by omega⟩
    Mat.tr (Mat.mul Q (Mat.smul QComplex.negI (Mat.comm Hc rho))) = 0 := by
  intro Q rho
  apply Mat.tr_Q_comm_eq_zero Q Hc rho
  · apply Mat.ext; intro i j
    simp only [Q, rho, Mat.mul, Mat.ketBra, Mat.zero]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero 2
    · intro k
      rcases k with ⟨kv, hkv⟩
      have hcases : kv = 0 ∨ kv = 1 := by omega
      cases hcases with
      | inl h0 => subst h0; simp [QComplex.zero_mul]
      | inr h1 => subst h1; simp [QComplex.mul_zero]
  · apply Mat.ext; intro i j
    simp only [Q, rho, Mat.mul, Mat.ketBra, Mat.zero]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero 2
    · intro k
      rcases k with ⟨kv, hkv⟩
      have hcases : kv = 0 ∨ kv = 1 := by omega
      cases hcases with
      | inl h0 => subst h0; simp [QComplex.mul_zero]
      | inr h1 => subst h1; simp [QComplex.zero_mul]

/-- Helper: power addition law on `Rat`. -/
theorem rat_pow_add (r : Rat) (a b : Nat) : r ^ (a + b) = r ^ a * r ^ b := by
  induction b with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ b ih =>
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

/-- Exact geometric-series normalization identity for the dual-rail SSH zero mode
    at arbitrary membrane width `ℓ`: `(1 - ζ^2) ∑_{j=0}^{ℓ} ζ^{2j} = 1 - ζ^{2ℓ+2}`. -/
def sshWeightSum (zeta : Rat) : Nat → Rat
  | 0 => 1
  | l + 1 => sshWeightSum zeta l + zeta ^ (2 * (l + 1))

theorem ssh_geometric_normalization (zeta : Rat) (l : Nat) :
    (1 - zeta ^ 2) * sshWeightSum zeta l = 1 - zeta ^ (2 * l + 2) := by
  induction l with
  | zero =>
    simp [sshWeightSum, Rat.mul_one]
  | succ l ih =>
    simp only [sshWeightSum, Rat.mul_add, ih]
    have hpow : zeta ^ 2 * zeta ^ (2 * (l + 1)) = zeta ^ (2 * (l + 1) + 2) := by
      have hexp : 2 + 2 * (l + 1) = 2 * (l + 1) + 2 := by omega
      rw [← rat_pow_add, hexp]
    have h2 : 2 * l + 2 = 2 * (l + 1) := by omega
    rw [h2]
    have hdist : (1 - zeta ^ 2) * zeta ^ (2 * (l + 1)) =
                 zeta ^ (2 * (l + 1)) - zeta ^ 2 * zeta ^ (2 * (l + 1)) := by grind
    rw [hdist, hpow]
    grind

/-- Proposition 7.1 (Exact logical and bulk sum-rule decomposition from site completeness). -/
theorem proposition_7_1_ssh_sum_rules (w bulkSum : Rat)
    (hComplete : w + bulkSum = 1) :
    w * w = w ^ 2 ∧ w * bulkSum = w * (1 - w) := by
  constructor
  · simp [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  · have hb : bulkSum = 1 - w := by grind
    rw [hb]

/-- Theorems 7.4 and 7.5 (Exact SSH autonomous controller-growth threshold):
    For `m > 0`, `q ≥ 0`, `g ≥ 0`, the achievable trace-error exponent `min(4m, 2m+q) + g`
    attains the ideal logical exponent `4m` if and only if `g ≥ max(0, 2m - q)`. -/
theorem theorems_7_4_and_7_5_ssh_threshold (m q g : Rat)
    (hm : (0 : Rat) < m) (hq : (0 : Rat) ≤ q) (hg : (0 : Rat) ≤ g) :
    min (4 * m) (2 * m + q) + g ≥ 4 * m ↔ g ≥ max 0 (2 * m - q) := by
  have _ := hm; have _ := hq
  by_cases hqm : 2 * m ≤ q
  · have hmin : min (4 * m) (2 * m + q) = 4 * m := by
      simp [min]; grind
    have hmax : max (0 : Rat) (2 * m - q) = 0 := by
      simp [max]; grind
    rw [hmin, hmax]
    constructor <;> intro _ <;> grind
  · have hmin : min (4 * m) (2 * m + q) = 2 * m + q := by
      simp [min]; grind
    have hmax : max (0 : Rat) (2 * m - q) = 2 * m - q := by
      simp [max]; grind
    rw [hmin, hmax]
    constructor <;> intro h <;> grind

end GKLSLeakyManifoldV2
