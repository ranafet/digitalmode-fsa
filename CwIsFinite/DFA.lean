import Lean

/-- A DFA with an explicit finite enumeration of all its states. -/
structure DFA (α : Type) where
  State : Type
  states : List State
  states_complete : ∀ state : State, state ∈ states
  start : State
  transition : State → α → State
  accepting : State → Bool

def runAux {State α : Type} (transition : State → α → State)
    (state : State) : List α → State
  | [] => state
  | symbol :: rest => runAux transition (transition state symbol) rest

@[simp] theorem runAux_nil {State α : Type} (transition : State → α → State)
    (state : State) : runAux transition state [] = state := rfl

@[simp] theorem runAux_cons {State α : Type} (transition : State → α → State)
    (state : State) (symbol : α) (rest : List α) :
    runAux transition state (symbol :: rest) =
      runAux transition (transition state symbol) rest := rfl

def DFA.runFrom {α : Type} (M : DFA α) (state : M.State) (input : List α) : M.State :=
  runAux M.transition state input

def DFA.run {α : Type} (M : DFA α) (input : List α) : M.State :=
  M.runFrom M.start input

def DFA.accepts {α : Type} (M : DFA α) (input : List α) : Prop :=
  M.accepting (M.run input) = true

def IsRegular {α : Type} (language : List α → Prop) : Prop :=
  ∃ M : DFA α, ∀ input, language input ↔ M.accepts input
