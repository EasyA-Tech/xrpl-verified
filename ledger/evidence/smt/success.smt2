(set-logic QF_UFBV)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun code () (_ BitVec 32))
(assert
 (let ((?x151 (ite (and (bvsge code (_ bv0 32)) (bvsle code (_ bv0 32))) (_ bv1 64) (_ bv0 64))))
(let (($x3960 (or (not (and (= ((_ extract 31 1) code) (_ bv0 31)) (= ((_ extract 31 31) code) (_ bv0 1)))) (= ((_ extract 0 0) code) (_ bv1 1)))))
(let ((?x222 (ite $x3960 (_ bv0 64) (_ bv1 64))))
(let (($x4978 (or (and true (and (distinct ?x222 ?x151) true)))))
(let (($x160 (not (or true))))
(or $x160 $x4978)))))))
(check-sat)
