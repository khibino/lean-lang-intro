/-- (Lean の標準の) 自然数上の述語 -/
def P (n : Nat) : Prop := n = n

example : ∀ a : Nat, P a := by
  -- x : Natが∀に与えられたとする
  intro x

  -- Pを展開すればあきらか
  dsimp [P]
  -- rfl

/-- すべての自然数xについて P x が成り立つなら、 P 0 も成り立つ -/
example (P : Nat → Prop) (h : ∀ x : Nat, P x ) := by
  -- h を 0 に適用すればあきらか
  exact h 0

/-- 偶数であることを表す述語 -/
def even (n : Nat) : Prop := ∃ m : Nat, n = m + m

/-- 4 : Nat は偶数 -/
example : even 4 := by
  exists 2

example (α : Type) (P Q : α → Prop) (h : ∃ x : α, P x ∧ Q x)
    : ∃ x : α, Q x := by
  -- 仮定 h が存在を主張している y を取り出す
  obtain ⟨y, hy⟩ := h

  -- この y が求めるものである
  exists y

  -- なぜなら、 P y ∧ Q y が成り立つから
  exact hy.right

example (α : Type) (P Q : α → Prop) (h : ∃ x : α, P x ∧ Q x)
    : ∃ x : α, Q x := by
  obtain ⟨y, ⟨_, hq⟩ ⟩ := h
  exists y
  -- exact hq

/-- 人間たちの集合 -/
opaque Human : Type

/-- 愛の関係 -/
opaque Love : Human → Human → Prop

-- 専用の中置記法を用意する
@[inherit_doc] infix:50 "-♥→" => Love

/-- すべての人に愛されているアイドルが存在する -/
def IdolExists : Prop :=
  ∃ idol : Human, ∀ who : Human, who -♥→ idol

-- def IdolExistsVal : ∃ idol : Human, ∀ person : Human, person -♥→ idol

example : Prop :=
  ∃ idol : Human, ∀ who : Human, who -♥→ idol

/-- 誰でも好きな人の1人くらいいる -/
def EveryoneLovesSomeone : Prop :=
  ∀ h : Human, ∃ tgt : Human, h -♥→ tgt

#check ∃ philan : Human, ∀ h : Human, philan -♥→ h

def PhilanExists : Prop :=
  ∃ philan : Human, ∀ h : Human, philan -♥→ h

#check ∀ h : Human, ∃ lover : Human, lover -♥→ h

def EveryoneLoved : Prop :=
  ∀ h : Human, ∃ lover : Human, lover -♥→ h

example : PhilanExists → EveryoneLoved := by
  -- 博愛主義者の存在を仮定する
  intro h

  -- 存在が主張されている博愛主義者を philan とする
  -- このとき定義から h : ∀ human : Human, philan -♥→ human が成り立つ
  obtain ⟨philan, h⟩ := h

  -- このとき EveryoneLoved を示したい
  -- 定義より、 ∀ (h : Human), ∃ lover, lover -♥→ h を示せばよい
  dsimp [EveryoneLoved]

  -- そこで任意に human : Human
  intro human

  -- ここで ∃ lover : Human, lover -♥→ human を示したいが、
  -- lover = philan とすればよい
  exists philan

  -- なぜなら、 philan -♥→ human が成り立つからである
  -- これで示すべきことが言えた
  exact h human

/-- 3.3.4 練習問題 -/
example : IdolExists → EveryoneLovesSomeone := by
  intro ⟨idol, idolAlwaysLoved⟩
  -- dsimp [EveryoneLovesSomeone]
  intro who
  exists idol
  exact idolAlwaysLoved who
