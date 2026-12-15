(set-logic QF_UFBV)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun code () (_ BitVec 32))
(assert
 (let ((?x135 (ite (and (bvsge code (_ bv4294966997 32)) (bvsle code (_ bv4294967096 32))) (_ bv1 64) (_ bv0 64))))
(let (($x4361 (and (bvule ((_ extract 6 0) code) (_ bv84 7)) (or (not (= ((_ extract 6 6) code) (_ bv0 1))) (bvule (_ bv57 6) ((_ extract 5 0) code))))))
(let (($x405 (and (= ((_ extract 31 7) (bvadd (_ bv299 32) code)) (_ bv0 25)) (= ((_ extract 31 31) (bvadd (_ bv299 32) code)) (_ bv0 1)))))
(let ((?x2365 (ite (or (not $x405) $x4361) (_ bv0 64) (_ bv1 64))))
(let (($x407 (or (and true (and (distinct ?x2365 ?x135) true)))))
(let (($x160 (not (or true))))
(or $x160 $x407))))))))
(check-sat)
